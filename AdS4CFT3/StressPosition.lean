import AdS4CFT3.StressDistribution
import AdS4CFT3.CurrentPosition

/-! # Separated stress correlator in position space

The fourth order distribution is identified with the standard inversion-tensor
structure of a dimension-three stress tensor on punctured Euclidean space.
All transfers of distributional derivatives to kernels are integration by parts
against arbitrary compactly supported Schwartz functions missing the insertion. -/
noncomputable section
namespace AdS4CFT3.CFT.Stress
open Spin Riesz Current Real Set Filter MeasureTheory TemperedDistribution Laplacian LineDeriv
open scoped SchwartzMap Topology

def Reg (g : X→ℝ) := ∀ x:E3, x≠0 → ContinuousAt (fun y:E3 => g y.ofLp) x

structure Rep (t : 𝓢'(E3,ℂ)) (g : X→ℝ) : Prop where
  cont : Reg g
  eval : ∀ (f : 𝓢(E3,ℂ)), HasCompactSupport (f:E3→ℂ) → (0:E3)∉tsupport (f:E3→ℂ) →
    t f = ∫ x:E3, g x.ofLp • f x

lemma Rep.add {t u : 𝓢'(E3,ℂ)} {g h : X→ℝ} (a : Rep t g) (b : Rep u h) :
    Rep (t+u) (fun x => g x+h x) where
  cont x hx := (a.cont x hx).add (b.cont x hx)
  eval f hc hs := by
    change t f+u f=_
    rw [a.eval f hc hs,b.eval f hc hs,← integral_add (sep_integrable a.cont f hc hs) (sep_integrable b.cont f hc hs)]
    simp only [add_smul]

lemma Rep.sub {t u : 𝓢'(E3,ℂ)} {g h : X→ℝ} (a : Rep t g) (b : Rep u h) :
    Rep (t-u) (fun x => g x-h x) where
  cont x hx := (a.cont x hx).sub (b.cont x hx)
  eval f hc hs := by
    change t f-u f=_
    rw [a.eval f hc hs,b.eval f hc hs,← integral_sub (sep_integrable a.cont f hc hs) (sep_integrable b.cont f hc hs)]
    simp only [sub_smul]

lemma Rep.scale {t : 𝓢'(E3,ℂ)} {g : X→ℝ} (a : Rep t g) (b : ℝ) :
    Rep ((b:ℂ) • t) (fun x => b*g x) where
  cont x hx := (a.cont x hx).const_mul b
  eval f hc hs := by
    change (b:ℂ)*t f=_
    rw [a.eval f hc hs,← integral_const_mul]
    simp [Complex.real_smul,mul_assoc]

lemma Rep.line {t : 𝓢'(E3,ℂ)} {g h : X→ℝ} (a : Rep t g) (i : Fin 3) (rg : Reg h)
    (dh : ∀x:X, x≠0 → PartialAt i g x (h x)) : Rep (∂_{axis i} t) h where
  cont := rg
  eval f hc hs := by
    change t (-(∂_{axis i} f))=_
    rw [map_neg,a.eval _ (compact_derivative f hc i) (sep_derivative f hs i),
      sep_ibp i a.cont rg (fun _ hx => cartesian_line (dh _ (coords_ne hx))) f hc hs,neg_neg]

lemma Rep.laplacian {t : 𝓢'(E3,ℂ)} {h : Fin 3→X→ℝ}
    (a : ∀ i, Rep (∂_{axis i} (∂_{axis i} t)) (h i)) : Rep (Δ t) (fun x => ∑ i, h i x) where
  cont x hx := by
    simp only [Fin.sum_univ_three]
    exact (((a 0).cont x hx).add ((a 1).cont x hx)).add ((a 2).cont x hx)
  eval f hc hs := by
    rw [TemperedDistribution.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 3) ℝ)]
    simp only [EuclideanSpace.basisFun_apply]
    change ((∑ i, ∂_{axis i} (∂_{axis i} t)):𝓢'(E3,ℂ)) f = _
    rw [show ((∑ i, ∂_{axis i} (∂_{axis i} t)):𝓢'(E3,ℂ)) f = ∑ i, (∂_{axis i} (∂_{axis i} t)) f by simp only [Fin.sum_univ_three]; rfl]
    simp_rw [(a _).eval f hc hs]
    rw [← integral_finsetSum]
    · simp only [Finset.sum_smul]
    · intro i _; exact sep_integrable (a i).cont f hc hs

def V (k l : Fin 3) (x : X) := δ k l/(sqr x)^2 - 2*x k*x l/(sqr x)^3
def A (i k l : Fin 3) (x : X) := -(4*δ k l*x i + 2*(δ i k*x l+δ i l*x k))
def dA (j i k l : Fin 3) := -(4*δ k l*δ j i + 2*(δ i k*δ j l+δ i l*δ j k))
def V1 (i k l : Fin 3) (x : X) := A i k l x/(sqr x)^3 + 12*x k*x l*x i/(sqr x)^4
def V2 (j i k l : Fin 3) (x : X) :=
  dA j i k l/(sqr x)^3 + (-6*A i k l x*x j +
   12*(δ j k*x l*x i+x k*δ j l*x i+x k*x l*δ j i))/(sqr x)^4 -
   96*x k*x l*x i*x j/(sqr x)^5

lemma V_eq {x : X} (hx : x≠0) (i j : Fin 3) : V i j x=vectorTwo 2 x i j := by
  rw [V,vectorTwo,reflection,Real.rpow_neg (sqr_pos hx).le,Real.rpow_two]
  field_simp [(sqr_pos hx).ne']

lemma V_reg (i j : Fin 3) : Reg (V i j) := by
  intro x hx; simp only [V,sqr_coords]; fun_prop (disch:=positivity [norm_pos_iff.mpr hx])

lemma V1_reg (i j k : Fin 3) : Reg (V1 i j k) := by
  intro x hx; simp only [V1,A,sqr_coords]; fun_prop (disch:=positivity [norm_pos_iff.mpr hx])

lemma V2_reg (j i k l : Fin 3) : Reg (V2 j i k l) := by
  intro x hx; simp only [V2,A,sqr_coords]; fun_prop (disch:=positivity [norm_pos_iff.mpr hx])

lemma A_has (x : X) (j i k l : Fin 3) : PartialAt j (A i k l) x (dA j i k l) := by
  exact (((coord_has x j i).const_mul (4*δ k l)).fun_add
    ((((coord_has x j l).const_mul (δ i k)).fun_add ((coord_has x j k).const_mul (δ i l))).const_mul 2)).neg

lemma V_has {x : X} (hx : x≠0) (i k l : Fin 3) : PartialAt i (V k l) x (V1 i k l x) := by
  have nz (n : ℕ) : sqr (shift x i 0)^n ≠ 0 := by simpa using pow_ne_zero n (sqr_pos hx).ne'
  have h := ((hasDerivAt_const (0:ℝ) (δ k l)).fun_div ((sqr_has x i).fun_pow 2) (nz 2)).fun_sub
    ((((coord_has x i k).const_mul 2).fun_mul (coord_has x i l)).fun_div ((sqr_has x i).fun_pow 3) (nz 3))
  apply h.congr_deriv
  simp only [shift_zero,V1,A]
  field_simp [(sqr_pos hx).ne']; ring

lemma V1_has {x : X} (hx : x≠0) (j i k l : Fin 3) : PartialAt j (V1 i k l) x (V2 j i k l x) := by
  have nz (n : ℕ) : sqr (shift x j 0)^n ≠ 0 := by simpa using pow_ne_zero n (sqr_pos hx).ne'
  have h := ((A_has x j i k l).fun_div ((sqr_has x j).fun_pow 3) (nz 3)).fun_add
    (((((coord_has x j k).const_mul 12).fun_mul (coord_has x j l)).fun_mul (coord_has x j i)).fun_div ((sqr_has x j).fun_pow 4) (nz 4))
  apply h.congr_deriv
  simp only [shift_zero,V2]
  field_simp [(sqr_pos hx).ne']; ring

lemma current_rep (k l : Fin 3) : Rep (current k l) (V k l) where
  cont := V_reg k l
  eval f hc hs := by
    rw [current_restricted k l f hc hs]
    apply integral_congr_ae
    filter_upwards [volume.ae_ne (0:E3)] with x hx
    rw [V_eq (coords_ne hx)]

lemma hess_rep (i j k l : Fin 3) : Rep (∂_{axis i} (∂_{axis j} (current k l))) (V2 i j k l) :=
  ((current_rep k l).line j (V1_reg j k l) (fun _ hx => V_has hx j k l)).line i (V2_reg i j k l) (fun _ hx => V1_has hx i j k l)

def L (k l : Fin 3) (x : X) := 8*δ k l/(sqr x)^3 - 12*x k*x l/(sqr x)^4
def QV (i j k l : Fin 3) (x : X) := δ i j*(∑ m, V2 m m k l x)-V2 i j k l x

lemma lap_trace {x : X} (hx : x≠0) (k l : Fin 3) : ∑ m, V2 m m k l x = L k l x := by
  have hh (m : Fin 3) : V2 m m k l x =
      (-4*δ k l/(sqr x)^3 + 12*x k*x l/(sqr x)^4) + (-4/(sqr x)^3)*(δ m k*δ m l) +
      (24*δ k l/(sqr x)^4-96*x k*x l/(sqr x)^5)*x m^2 +
      (24*x l/(sqr x)^4)*(δ m k*x m) + (24*x k/(sqr x)^4)*(δ m l*x m) := by
    simp only [V2,A,dA,show δ m m=1 by simp [δ]]
    ring
  have hk : (∑ m, δ m k*δ m l)=δ k l := by simp [δ,eq_comm]
  have hv (j : Fin 3) : (∑ m, δ m j*x m)=x j := by simp [δ,ite_mul]
  simp_rw [hh,Finset.sum_add_distrib,← Finset.mul_sum]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,hk,hv,← sqr_sum,L]
  field_simp [(sqr_pos hx).ne']; ring

lemma term_rep (i j k l : Fin 3) : Rep (term i j k l) (QV i j k l) :=
  ((Rep.laplacian (fun m => hess_rep m m k l)).scale (δ i j)).sub (hess_rep i j k l)

set_option maxHeartbeats 800000 in
lemma coordinate_stress {x : X} (hx : x≠0) (i j k l : Fin 3) :
    (1/24:ℝ)*(QV i k j l x+QV i l j k x-QV i j k l x) = tensorTwo 3 x i j k l := by
  simp only [QV,lap_trace hx]
  simp only [L,V2,dA,A,tensorTwo,shape,reflection,
    Real.rpow_neg (sqr_pos hx).le,show (sqr x)^(3:ℝ)=(sqr x)^3 by norm_num]
  simp only [delta_symm k j,delta_symm l j,delta_symm l k]
  field_simp [(sqr_pos hx).ne']
  ring

/-- The extension genuinely restricts to |x|⁻⁶[(IᵢₖIⱼₗ+IᵢₗIⱼₖ)/2−δᵢⱼδₖₗ/3]. -/
theorem stress_restricted (i j k l : Fin 3) (f : 𝓢(E3,ℂ)) (hc : HasCompactSupport (f:E3→ℂ))
    (hs : (0:E3)∉tsupport (f:E3→ℂ)) :
    stress i j k l f = ∫ x:E3, tensorTwo 3 x.ofLp i j k l • f x := by
  have H := (((term_rep i k j l).add (term_rep i l j k)).sub (term_rep i j k l)).scale (1/24:ℝ)
  rw [stress,← show ((1/24:ℝ):ℂ)=(1/24:ℂ) by norm_num,H.eval f hc hs]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (0:E3)] with x hx
  rw [coordinate_stress (coords_ne hx)]

end AdS4CFT3.CFT.Stress
