import AdS4CFT3.ThermalHairTransferHorizon

/-!
# Uniform-in-radius coefficient and two-sided finite-distance propagation

For any fixed nonzero real frequency and any finite angular eigenvalue,
the reduced tortoise potential divided by F is bounded on the *whole*
exterior. Its finite-distance exponential envelope permits transport
of zero or positive transfer energy from a singular tortoise endpoint
without assuming local uniqueness there. No positivity of the BF
mass or of the Regge–Wheeler potential is used.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qRWPotentialCap (R lam : ℝ) := (1/4:ℝ)+|lam|/R^2+2*|qVacMass R|/R^3
def qRWTransferRate (R lam ω : ℝ) := qRWPotentialCap R lam/|ω|

lemma qRWPotential_bound {R r : ℝ} (lam : ℝ) (P : 0<R) (U : R≤r) :
    |qRWSchwarzPotential R lam r|≤qRWPotentialCap R lam := by
  have p:=P.trans_le U
  have x:=div_le_div_of_nonneg_left (abs_nonneg lam) (sq_pos_of_pos P) (pow_le_pow_left₀ P.le U 2)
  have y:=div_le_div_of_nonneg_left (mul_nonneg (by norm_num : (0:ℝ)≤2) (abs_nonneg (qVacMass R)))
    (pow_pos P 3) (pow_le_pow_left₀ P.le U 3)
  unfold qRWSchwarzPotential qRWPotentialCap
  calc
    _≤|-(1/4:ℝ)+lam/r^2|+|2*qVacMass R/r^3| := abs_add_le .. 
    _≤|-(1/4:ℝ)|+|lam/r^2|+|2*qVacMass R/r^3| := by gcongr; exact abs_add_le ..
    _≤_ := by
      simp only [abs_neg,abs_div,abs_mul,abs_of_nonneg (sq_nonneg r),abs_of_pos (pow_pos p 3)]
      norm_num; linarith

lemma qRWTransfer_point_bound {K cap ω x y : ℝ} (A : |K|≤cap) (W : ω≠0) :
    |2*K*x*y|≤(cap/|ω|)*(y^2+ω^2*x^2) := by
  have w:=abs_pos.mpr W
  have S : 2*|ω| *|x| *|y|≤y^2+ω^2*x^2 := by
    have p:=sq_nonneg (|ω| *|x|-|y|)
    nlinarith [sq_abs ω,sq_abs x,sq_abs y,
      show (|ω| *|x|)^2=ω^2*x^2 by rw [mul_pow,sq_abs,sq_abs]]
  calc
    _ = (|K|/|ω|)*(2*|ω| *|x| *|y|) := by rw [abs_mul,abs_mul,abs_mul]; norm_num; field_simp [w.ne']
    _ ≤ (cap/|ω|)*(y^2+ω^2*x^2) := by
      exact mul_le_mul (div_le_div_of_nonneg_right A w.le) S (by positivity) (div_nonneg ((abs_nonneg K).trans A) w.le)

theorem qRWPairEnergy_deriv_bound {R lam ω r : ℝ} {u v : ℝ→ℝ}
    (P : 0<R) (N : 1<3*R^2) (U : R<r) (W : ω≠0) (Q : QSchwFrequencyPair R lam 0 ω u v) :
    |deriv (qRWPairEnergy R ω u v) r|≤qRWTransferRate R lam ω*qRWPairEnergy R ω u v r := by
  obtain ⟨x,y⟩:=qSchwFrequencyPair_scattering_axis Q
  have X:=qRWTransferEnergy_jet P N U x
  have Y:=qRWTransferEnergy_jet P N U y
  have J:HasDerivAt (qRWPairEnergy R ω u v) _ r:=X.fun_add Y
  rw [J.deriv]
  have A:=qRWPotential_bound lam P U.le
  have a:=qRWTransfer_point_bound (x:=qRWField u r) (y:=qRWMomentum R u r) A W
  have b:=qRWTransfer_point_bound (x:=qRWField v r) (y:=qRWMomentum R v r) A W
  unfold qRWTransferRate qRWPairEnergy qRWTransferEnergy
  exact (abs_add_le ..).trans ((add_le_add a b).trans_eq (by ring))

lemma qRW_exponential_jet (R c r : ℝ) : HasDerivAt (fun x : ℝ=>Real.exp (c*(x-R))) (Real.exp (c*(r-R))*c) r := by
  simpa using (((hasDerivAt_id' r).sub_const R).const_mul c).exp

/-- A two-sided Gronwall envelope from a one-sided finite horizon
reading. Neither E' at the horizon nor differentiability there is needed. -/
theorem qRW_horizon_comparison {R C e0 : ℝ} {e : ℝ→ℝ}
    (D : ∀ r, R<r → DifferentiableAt ℝ e r)
    (A : ∀ r, R<r → |deriv e r|≤C*e r)
    (L : Tendsto e (𝓝[>]R) (𝓝 e0)) {r : ℝ} (U : R<r) :
    Real.exp (-(C*(r-R)))*e0≤e r ∧ e r≤Real.exp (C*(r-R))*e0 := by
  let w (c x : ℝ):=Real.exp (c*(x-R))
  have W (c : ℝ) : Tendsto (w c) (𝓝[>]R) (𝓝 1) := by
    have h:=(qRW_exponential_jet R c R).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi R))
    simpa [w] using h
  have J (c x : ℝ) (p : R<x) : HasDerivAt (fun a=>w c a*e a)
      (w c x*c*e x+w c x*deriv e x) x := (qRW_exponential_jet R c x).fun_mul (D x p).hasDerivAt
  have M : MonotoneOn (fun x=>w C x*e x) (Ioi R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi R)
    · exact fun x p=>(J C x p).continuousAt.continuousWithinAt
    · exact fun x p=>(J C x (interior_subset p)).differentiableAt.differentiableWithinAt
    · intro x p; have h:=interior_subset p
      rw [(J C x h).deriv]
      have b:=mul_nonneg (Real.exp_pos (C*(x-R))).le (show 0≤C*e x+deriv e x by linarith [(abs_le.mp (A x h)).1])
      dsimp [w]; linarith only [b]
  have B : AntitoneOn (fun x=>w (-C) x*e x) (Ioi R) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi R)
    · exact fun x p=>(J (-C) x p).continuousAt.continuousWithinAt
    · exact fun x p=>(J (-C) x (interior_subset p)).differentiableAt.differentiableWithinAt
    · intro x p; have h:=interior_subset p
      rw [(J (-C) x h).deriv]
      have S:=mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos ((-C)*(x-R))).le
        (show deriv e x-C*e x≤0 by linarith [(abs_le.mp (A x h)).2])
      dsimp [w]; linarith only [S]
  have lo:e0≤w C r*e r:=by
    have h:Tendsto (fun x=>w C x*e x) (𝓝[>]R) (𝓝 e0):=by simpa using (W C).mul L
    apply le_of_tendsto h; filter_upwards [Ioo_mem_nhdsGT U] with x p using M p.1 U p.2.le
  have hi:w (-C) r*e r≤e0:=by
    have h:Tendsto (fun x=>w (-C) x*e x) (𝓝[>]R) (𝓝 e0):=by simpa using (W (-C)).mul L
    apply ge_of_tendsto h; filter_upwards [Ioo_mem_nhdsGT U] with x p using B p.1 U p.2.le
  have a := mul_le_mul_of_nonneg_left lo (Real.exp_pos (-(C*(r-R)))).le
  have b := mul_le_mul_of_nonneg_left hi (Real.exp_pos (C*(r-R))).le
  dsimp [w] at a b
  rw [←mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at a
  rw [←mul_assoc,←Real.exp_add,show C*(r-R)+ -C*(r-R)=0 by ring,Real.exp_zero,one_mul] at b
  exact ⟨a,b⟩

#print axioms qRW_horizon_comparison
#print axioms qRWPairEnergy_deriv_bound
end
end AdS4CFT3.Scalar.Thermal
