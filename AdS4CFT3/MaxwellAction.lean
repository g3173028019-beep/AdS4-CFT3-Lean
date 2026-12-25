import AdS4CFT3.CurrentDictionary
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The reduced Maxwell action and the spin-one two-point coefficient

The mode's angular sine and cosine polarizations have the same norm. After
dividing by that common spatial mode norm, the positive Euclidean action is
(2g²)⁻¹∫ (|A'|²+½Σᵢⱼ|kᵢAⱼ−kⱼAᵢ|²) dz. The ½ removes double counting of
antisymmetric spatial components. We evaluate this integral on the unique
IR-regular Maxwell solution. For W=−S_on-shell the canonical parity-even
position-space current coefficient is 2/(π²g²).
-/
noncomputable section
namespace AdS4CFT3.Maxwell.Action

open Real Set Filter MeasureTheory CFT CFT.Spin CFT.Current FourierTransform
open scoped SchwartzMap FourierTransform

def actionDensity (k : X) (U : Amplitude) (z : ℝ) : ℝ :=
  (∑ i, (deriv (U i) z)^2) + (∑ i, ∑ j, (k i*U j z-k j*U i z)^2)/2

def action (g : ℝ) (k : X) (U : Amplitude) : ℝ :=
  (∫ z in Ioi 0, actionDensity k U z)/(2*g^2)

lemma magnetic_identity (k b : X) :
    (∑ i, ∑ j, (k i*b j-k j*b i)^2)/2 = sqr k*sqr b-(dot k b)^2 := by
  simp [sqr,dot,Fin.sum_univ_three]; ring

lemma sqr_scale (b : X) (c : ℝ) : sqr (fun i => b i*c) = sqr b*c^2 := by
  simp [sqr,dot,Fin.sum_univ_three]; ring

lemma regular_density {k : X} (hk : k≠0) (a : X) (z : ℝ) :
    actionDensity k (regular k a) z =
      (2*(Scalar.momentumNorm k)^2*sqr (transverse k a))*(Scalar.profile (Scalar.momentumNorm k) z)^2 := by
  let q := Scalar.momentumNorm k
  let t := Scalar.profile q z
  have hm (i j : Fin 3) : (k i*regular k a j z-k j*regular k a i z)^2 =
    (k i*transverse k a j-k j*transverse k a i)^2*t^2 := by
    dsimp only [regular,longitudinal,t,q]
    ring
  unfold actionDensity
  simp_rw [hm,← Finset.sum_mul]
  have hmag := magnetic_identity k (transverse k a)
  rw [dot_transverse hk] at hmag
  have hel : (∑ i, (deriv (regular k a i) z)^2) = sqr (transverse k a)*(-q*t)^2 := by
    rw [← sqr_scale,sqr_sum]
    simp only [regular_deriv,q,t]
  rw [hel]
  change _ + (∑ i, ∑ j, _)*t^2/2 = _
  rw [show (∑ i, ∑ j, (k i*transverse k a j-k j*transverse k a i)^2)*t^2/2 =
       ((∑ i, ∑ j, (k i*transverse k a j-k j*transverse k a i)^2)/2)*t^2 by ring,
    hmag,← momentum_sq k]
  dsimp [q,t]; ring

lemma momentum_positive {k : X} (hk : k≠0) : 0 < Scalar.momentumNorm k := by
  have h := sqr_pos hk
  rw [← momentum_sq] at h
  nlinarith [show 0≤Scalar.momentumNorm k from Real.sqrt_nonneg _]

theorem regular_action {k : X} (hk : k≠0) (g : ℝ) (a : X) :
    action g k (regular k a) = Scalar.momentumNorm k*sqr (transverse k a)/(2*g^2) := by
  let q := Scalar.momentumNorm k
  have hq : 0<q := momentum_positive hk
  have he : ∀ z : ℝ, (Scalar.profile q z)^2 = Real.exp (-(2*q)*z) := by
    intro z; unfold Scalar.profile; rw [sq,← Real.exp_add]; congr 1; ring
  unfold action
  simp_rw [regular_density hk]
  change (∫ z in Ioi 0, (2*q^2*sqr (transverse k a))*Scalar.profile q z^2)/(2*g^2)=_
  simp_rw [he]
  rw [integral_const_mul,integral_exp_mul_Ioi (a:=-(2*q)) (by linarith) 0]
  dsimp only [q] at *
  simp only [mul_zero,Real.exp_zero]
  field_simp [hq.ne']

lemma transverse_affine (k a b : X) (t : ℝ) (i : Fin 3) :
    transverse k (fun i => a i+b i*t) i=transverse k a i+transverse k b i*t := by
  unfold transverse longitudinal; rw [dot_add,dot_scale]; ring

lemma dot_comm (a b : X) : dot a b=dot b a := by simp [dot,mul_comm]

lemma dot_transverse_right {k : X} (hk : k≠0) (a b : X) :
    dot (transverse k a) (transverse k b)=dot (transverse k a) b := by
  have he : transverse k b = fun i => b i+k i*(-dot k b/sqr k) := by
    ext i; unfold transverse longitudinal; ring
  rw [he,dot_add,dot_scale,dot_comm _ k,dot_transverse hk]; ring

lemma sqr_affine (a b : X) (t : ℝ) :
    sqr (fun i => a i+b i*t)=sqr a+2*dot a b*t+sqr b*t^2 := by
  simp [sqr,dot,Fin.sum_univ_three]; ring

/-- First variation with an arbitrary real source polarization b, including
    longitudinal b. This proves normalization of the outward response rather
    than choosing it to match the correlator. -/
theorem variation {k : X} (hk : k≠0) (g : ℝ) (a b : X) :
    HasDerivAt (fun t => action g k (regular k (fun i => a i+b i*t)))
      (Scalar.momentumNorm k*dot (transverse k a) b/g^2) 0 := by
  simp_rw [regular_action hk,show ∀t, transverse k (fun i => a i+b i*t) =
    fun i => transverse k a i+transverse k b i*t from fun t => funext (transverse_affine k a b t),
    sqr_affine,dot_transverse_right hk]
  have hd := (((hasDerivAt_const (0:ℝ) (sqr (transverse k a))).fun_add
      ((hasDerivAt_id 0).const_mul (2*dot (transverse k a) b))).fun_add
      (((hasDerivAt_id (0:ℝ)).fun_pow 2).const_mul (sqr (transverse k b)))).const_mul (Scalar.momentumNorm k)
  apply (hd.div_const (2*g^2)).congr_deriv
  norm_num; ring

/-- Angular momentum of a Mathlib Fourier mode. -/
def angular (ξ : E3) : X := fun i => ξ i*(2*π)

lemma angular_sq (ξ : E3) : sqr (angular ξ) = ‖ξ‖^2*(2*π)^2 := by
  change sqr (fun i => ξ.ofLp i*(2*π))=_
  rw [sqr_scale,sqr_sum,EuclideanSpace.real_norm_sq_eq]

lemma angular_norm (ξ : E3) : Scalar.momentumNorm (angular ξ)=2*π*‖ξ‖ := by
  apply (sq_eq_sq₀ (show 0≤Scalar.momentumNorm (angular ξ) from Real.sqrt_nonneg _) (by positivity)).mp
  rw [momentum_sq,angular_sq]; ring

lemma angular_projector {ξ : E3} (hξ : ξ≠0) (i j : Fin 3) :
    projector (angular ξ) i j=δ i j-ξ i*ξ j/‖ξ‖^2 := by
  rw [projector,angular_sq]
  unfold angular
  field_simp [Real.pi_pos.ne',(norm_pos_iff.mpr hξ).ne']

/-- Minus the response matrix obtained by varying the positive Euclidean
    action gives the Fourier-space correlator of W=−S for all Schwartz tests,
    including across zero momentum. The absolute coefficient and sign depend
    on the stated normalization of the Maxwell field and source coupling. -/
theorem twoPoint_coefficient {g : ℝ} (hg : 0<g) (i j : Fin 3) (f : 𝓢(E3,ℂ)) :
    𝓕 ((2/((π:ℂ)^2*(g:ℂ)^2)) • current i j) f =
      ∫ ξ : E3, (-Scalar.momentumNorm (angular ξ)*projector (angular ξ) i j/g^2:ℝ) • f ξ := by
  rw [fourier_smul]
  change (2/((π:ℂ)^2*(g:ℂ)^2)) * 𝓕 (current i j) f = _
  rw [current_fourier,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (0:E3)] with ξ hξ
  change (2/((π:ℂ)^2*(g:ℂ)^2))*((-π^3*‖ξ‖*(δ i j-ξ i*ξ j/‖ξ‖^2):ℝ) • f ξ) = _
  rw [angular_projector hξ,angular_norm]
  simp only [Complex.real_smul]
  push_cast
  field_simp [show (π:ℂ)≠0 by exact_mod_cast Real.pi_pos.ne',show (g:ℂ)≠0 by exact_mod_cast hg.ne',
    show (‖ξ‖:ℂ)≠0 by exact_mod_cast (norm_pos_iff.mpr hξ).ne']

end AdS4CFT3.Maxwell.Action
