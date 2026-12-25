import AdS4CFT3.DiskQESCovariantFGRim

/-!
# Physical perimeter subtraction on a nonround null cut in AdS₄

The time and radial pieces of the boundary contour's tangent cancel,
so its length density is its radius, not the Euclidean length of its
spatial projection. We integrate the actual induced HRT area down to
the Poincaré z cutoff. For a finite quadrupole the discrepancy from
perimeter/ε−1 along every ray is controlled uniformly by O(ε);
hence the finite *area* is −2πL², not a shape-dependent artifact.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Covariant.Cutoff
open Harmonic

def boundaryNorm (σ r q φ : ℝ) := sqrt ((q*cos φ-r*sin φ)^2+(q*sin φ+r*cos φ)^2-(σ*q)^2)

theorem true_perimeter {σ r : ℝ} (unit : σ^2=1) (r0 : 0≤r) (q φ : ℝ) : boundaryNorm σ r q φ=r := by
  unfold boundaryNorm
  have H : (q*cos φ-r*sin φ)^2+(q*sin φ+r*cos φ)^2-(σ*q)^2=r^2 := by
    linear_combination (q^2+r^2)*(sin_sq_add_cos_sq φ)-q^2*unit
  rw [H,sqrt_sq r0]

theorem poincare_depth {R f : ℝ} (R0 : 0<R) (F : 0<f) (t σ φ : ℝ) :
    (centerEvent t (log R) (coneLog f) (coneTime σ f) φ).spatial.z=R*t/f := by
  change exp (log R + -log f)*t=R*t/f
  rw [exp_add,exp_log R0,exp_neg,exp_log F]; ring

theorem true_ray_area {a σ : ℝ} (S : σ^2=1) (A : a∈Ioo (0:ℝ) 1)
    (h p q : ℝ→ℝ) (u φ : ℝ) :
    (∫t in a..1,surfaceArea t u (h t) (nullTime σ (h t)) φ (p t) (q t)
      (σ*exp (h t)*p t) (σ*exp (h t)*q t))=1/a-1 := by
  have E : (∫t in a..1,surfaceArea t u (h t) (nullTime σ (h t)) φ (p t) (q t)
      (σ*exp (h t)*p t) (σ*exp (h t)*q t))=∫t in a..1,1/t^2 := by
    apply intervalIntegral.integral_congr_Ioo_of_le A.2.le
    intro t ht; exact null_area S ⟨A.1.trans ht.1,ht.2⟩ _ _ _ _ _
  have D (t:ℝ) (T:0<t) : HasDerivAt (fun x:ℝ=> -x⁻¹) (1/t^2) t := by
    apply ((hasDerivAt_id' t).inv T.ne').neg.congr_deriv; ring
  have I : ContinuousOn (fun t:ℝ=>1/t^2) (Icc a 1) := by
    intro t ht; exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 (A.1.trans_le ht.1).ne')).continuousWithinAt
  rw [E,intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x:ℝ=> -x⁻¹)
    (fun x hx=>D x (A.1.trans_le ((uIcc_of_le A.2.le) ▸ hx).1)) (I.intervalIntegrable_of_Icc A.2.le)]
  simp only [inv_one]; ring

def err (R ε b ω t : ℝ) := 1/t-R/(ε*(b+ω))
def errorConst (R b M : ℝ) := 2*M*(b+M)/(R*(b-M))

theorem ray_error_formula {R ε b ω t : ℝ} (T : 0<t) (P : 0<ε) (F : 0<b+ω)
    (crossing : R*t=ε*quadInv b ω t) :
    err R ε b ω t=2*ω*t/((1+t)*(b+ω)) := by
  have H : R=ε*quadInv b ω t/t := (eq_div_iff T.ne').mpr crossing
  unfold err; rw [H]; unfold quadInv
  field_simp [T.ne',P.ne',F.ne',(by linarith only [T] : 1+t≠0)] <;> ring

theorem uniform_ray_error {R ε b ω M : ℝ} (S : Small R ε b ω) (W : |ω|≤M) (B : M<b) :
    |err R ε b ω (edge R ε b ω)|≤errorConst R b M*ε := by
  let t:=edge R ε b ω
  have E:=edge_is_physical S; have T : t∈Ioo (0:ℝ) 1 := E.1
  have Q:=inv_radius_bounds (b:=b) (ω:=ω) ⟨T.1.le,T.2.le⟩
  have F : 0<b+ω := by linarith only [S.bound,neg_abs_le ω]
  have Q0 : 0<quadInv b ω t := (sub_pos.mpr S.bound).trans_le Q.1
  have X : R*t=ε*quadInv b ω t := (div_eq_iff Q0.ne').mp E.2
  have m : 0≤M := (abs_nonneg ω).trans W
  have M0 : 0<b-M := sub_pos.mpr B
  have P : b-M≤(1+t)*(b+ω) := by
    calc _≤b+ω := by linarith only [W,neg_abs_le ω]
         _≤_ := le_mul_of_one_le_left F.le (by linarith only [T.1])
  have R0 : t≤ε*(b+M)/R := by
    apply (le_div_iff₀ S.R_pos).mpr
    nlinarith only [X,mul_le_mul_of_nonneg_left (Q.2.trans (by linarith only [W] : b+|ω|≤b+M)) S.eps_pos.le]
  change |err R ε b ω t|≤_
  rw [ray_error_formula T.1 S.eps_pos F X,abs_div,abs_of_pos (M0.trans_le P),abs_mul,abs_mul,abs_of_pos two_pos,abs_of_pos T.1]
  calc _≤2*M*t/(b-M) := div_le_div₀ (mul_nonneg (mul_nonneg zero_le_two m) T.1.le) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left W zero_le_two) T.1.le) M0 P
       _≤2*M*(ε*(b+M)/R)/(b-M) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left R0 (by positivity)) M0.le
       _=_ := by unfold errorConst; field_simp [S.R_pos.ne',M0.ne'] <;> ring

theorem angular_error_bound {R ε b M : ℝ} (ω : ℝ→ℝ) (B : M<b)
    (W : ∀φ,|ω φ|≤M) (S : ∀φ,Small R ε b (ω φ)) :
    |∫φ in (0:ℝ)..2*π,err R ε b (ω φ) (edge R ε b (ω φ))|≤2*π*errorConst R b M*ε := by
  have H:=intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun φ=>err R ε b (ω φ) (edge R ε b (ω φ)))
    (a:=(0:ℝ)) (b:=2*π) (C:=errorConst R b M*ε)
    (fun φ _=>by rw [Real.norm_eq_abs]; exact uniform_ray_error (S φ) (W φ) B)
  rw [Real.norm_eq_abs,sub_zero,abs_of_pos (mul_pos two_pos pi_pos)] at H; linarith only [H]

#print axioms true_ray_area
#print axioms angular_error_bound
end AdS4CFT3.DiskQES.Covariant.Cutoff
