import AdS4CFT3.CFT
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.MellinTransform

/-!
# Euclidean CFT₃ scalar two-point functions in momentum space

The separated position-space power |x|^(-2s) is locally integrable for
0<s<3/2; its action on Schwartz functions is therefore canonical. We compute
its Fourier transform with the mathlib convention exp(-2πi x·ξ), by an
absolutely convergent Gaussian Mellin superposition. No prescription for the
ultraviolet continuation across s=3/2 is implied.
-/
noncomputable section

namespace AdS4CFT3.CFT.Riesz
open Set Filter MeasureTheory Real
open scoped SchwartzMap FourierTransform RealInnerProductSpace

/-- Position-space two-point kernel at one insertion fixed to the origin. -/
def power (s : ℝ) (x : E3) : ℝ := ‖x‖ ^ (-(2*s))

/-- Gaussian with the Fourier self-dual width convention. -/
def heat (t : ℝ) (x : E3) : ℝ := Real.exp (-(π * ‖x‖^2*t))

def weight (s t : ℝ) (x : E3) : ℝ := t^(s-1)*heat t x

def mellinFactor (s : ℝ) : ℝ := π^(-s)*Real.Gamma s

lemma heat_nonneg (t : ℝ) (x : E3) : 0 ≤ heat t x := (Real.exp_pos _).le
lemma weight_nonneg (s : ℝ) {t : ℝ} (ht : 0<t) (x : E3) : 0 ≤ weight s t x :=
  mul_nonneg (Real.rpow_nonneg ht.le _) (heat_nonneg _ _)

lemma integrable_weight {s : ℝ} (hs : 0<s) {x : E3} (hx : x≠0) :
    IntegrableOn (fun t => weight s t x) (Ioi 0) := by
  have hp : 0<π*‖x‖^2 := mul_pos Real.pi_pos (sq_pos_of_pos (norm_pos_iff.mpr hx))
  simpa [weight, heat, neg_mul, Real.rpow_one] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (s:=s-1) (p:=1) (by linarith) one_pos hp)

theorem mellin_heat {s : ℝ} (hs : 0<s) {x : E3} (hx : x≠0) :
    ∫ t in Ioi 0, weight s t x = mellinFactor s * power s x := by
  have h := norm_pos_iff.mpr hx
  unfold weight heat
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hs (mul_pos Real.pi_pos (sq_pos_of_pos h))]
  rw [one_div, Real.inv_rpow (by positivity : 0≤π*‖x‖^2), ← Real.rpow_neg (by positivity : 0≤π*‖x‖^2),
    Real.mul_rpow Real.pi_pos.le (sq_nonneg ‖x‖), ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul h.le]
  unfold power mellinFactor
  push_cast
  ring_nf

lemma power_nonneg (s : ℝ) (x : E3) : 0≤power s x := Real.rpow_nonneg (norm_nonneg _) _
lemma power_measurable (s : ℝ) : Measurable (power s) := measurable_id.norm.pow_const _

/-- Local integrability at the origin together with a bounded tail. -/
lemma integrable_power_mul {s : ℝ} (hs : 0<s) (hs' : s<3/2)
    {g : E3 → ℝ} {C : ℝ} (hg : Integrable g) (hn : ∀ x, 0≤g x) (hb : ∀ x, g x≤C) :
    Integrable (fun x => power s x * g x) := by
  let B := Metric.ball (0:E3) 1
  let F := fun x => power s x * g x
  have hm : AEStronglyMeasurable F volume :=
    (power_measurable s).aestronglyMeasurable.mul hg.aestronglyMeasurable
  have h₁ : IntegrableOn F B := by
    apply integrableOn_ball_of_norm_le_rpow (C:=C) (α:=2*s) (by simp [E3])
      (by simp [E3]; linarith) _ hm
    apply Eventually.of_forall
    intro x
    change |power s x * g x| ≤ C * power s x
    rw [abs_of_nonneg (mul_nonneg (power_nonneg _ _) (hn _)),mul_comm]
    exact mul_le_mul_of_nonneg_right (hb x) (power_nonneg _ _)
  have h₂ : IntegrableOn F Bᶜ := by
    apply Integrable.mono' (hg.restrict (s:=Bᶜ)) hm.restrict
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with x hx
    have h : 1≤‖x‖ := by simpa [B,Metric.mem_ball,dist_zero_right] using hx
    change |power s x*g x| ≤ g x
    rw [abs_of_nonneg (mul_nonneg (power_nonneg _ _) (hn _))]
    exact mul_le_of_le_one_left (hn x) (Real.rpow_le_one_of_one_le_of_nonpos h (by linarith))
  have := integrableOn_union.mpr ⟨h₁,h₂⟩
  simpa [F] using this

/-- The singular power times every Schwartz test function is absolutely
    integrable, including through the coincident insertion. -/
theorem integrable_weighted_norm {s : ℝ} (hs : 0<s) (hs' : s<3/2) (f : 𝓢(E3,ℂ)) :
    Integrable (fun x => power s x * ‖f x‖) :=
  integrable_power_mul hs hs' f.integrable.norm (fun x => norm_nonneg (f x)) (f.norm_le_seminorm ℝ)

/-- All Mellin/Fourier interchanges below are genuine Bochner–Fubini
    interchanges: the joint (x,t) integrand is absolutely integrable. -/
theorem joint_integrable {s : ℝ} (hs : 0<s) (hs' : s<3/2) (f : 𝓢(E3,ℂ)) :
    Integrable (fun p : E3×ℝ => weight s p.2 p.1 • f p.1)
      (volume.prod (volume.restrict (Ioi 0))) := by
  apply (integrable_prod_iff ?_).mpr
  · constructor
    · filter_upwards [volume.ae_ne (0:E3)] with x hx
      exact (integrable_weight hs hx).smul_const (f x)
    · apply ((integrable_weighted_norm hs hs' f).const_mul (mellinFactor s)).congr
      filter_upwards [volume.ae_ne (0:E3)] with x hx
      calc
        _ = (∫ t in Ioi 0, weight s t x) * ‖f x‖ := by rw [mellin_heat hs hx]; ring
        _ = _ := by
          rw [← integral_mul_const]
          apply setIntegral_congr_fun measurableSet_Ioi
          intro t ht
          dsimp only
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg s ht x)]
  · unfold weight heat
    fun_prop

/-- Pairing of the canonical position-space power with a general complex
    Schwartz function in three Euclidean dimensions. No complex conjugation. -/
def pair (s : ℝ) (f : 𝓢(E3,ℂ)) : ℂ := ∫ x, power s x • f x

def heatPair (f : 𝓢(E3,ℂ)) (t : ℝ) : ℂ := ∫ x, heat t x • f x

theorem pair_mellin {s : ℝ} (hs : 0<s) (hs' : s<3/2) (f : 𝓢(E3,ℂ)) :
    mellinFactor s • pair s f = ∫ t in Ioi 0, t^(s-1) • heatPair f t := by
  calc
    _ = ∫ x : E3, ∫ t in Ioi 0, weight s t x • f x := by
      rw [pair, ← integral_smul]
      apply integral_congr_ae
      filter_upwards [volume.ae_ne (0:E3)] with x hx
      rw [integral_smul_const, mellin_heat hs hx, mul_smul]
    _ = ∫ t in Ioi 0, ∫ x : E3, weight s t x • f x :=
      integral_integral_swap (joint_integrable hs hs' f)
    _ = _ := by simp only [weight,heatPair,mul_smul,integral_smul]


lemma heat_eq_cexp (t : ℝ) (x : E3) :
    (heat t x : ℂ) = Complex.exp (-((π*t:ℝ):ℂ)*(‖x‖:ℂ)^2) := by
  rw [heat,Complex.ofReal_exp]; congr 1; push_cast; ring

lemma heat_fourier {t : ℝ} (ht : 0<t) (x : E3) :
    𝓕 (fun y : E3 => (heat t y : ℂ)) x =
      (t^(-(3/2:ℝ)):ℝ) • (heat t⁻¹ x:ℂ) := by
  have hp : 0<π*t := mul_pos Real.pi_pos ht
  have hr : (π:ℂ)/((π*t:ℝ):ℂ) = ((t⁻¹:ℝ):ℂ) := by
    push_cast
    field_simp [show (π:ℂ)≠0 by exact_mod_cast Real.pi_pos.ne']
  have hd : (Module.finrank ℝ E3 / 2 : ℂ) = ((3/2:ℝ):ℂ) := by simp [E3]
  rw [show (fun y : E3 => (heat t y:ℂ)) = _ from funext (heat_eq_cexp t),
    fourier_gaussian_innerProductSpace (by simpa using hp),hr,hd,
    ← Complex.ofReal_cpow (inv_nonneg.mpr ht.le),Real.inv_rpow ht.le,← Real.rpow_neg ht.le,
    heat_eq_cexp,Complex.real_smul]
  congr 2
  push_cast
  field_simp [show (π:ℂ)≠0 by exact_mod_cast Real.pi_pos.ne',show (t:ℂ)≠0 by exact_mod_cast ht.ne']

lemma heatPair_fourier (f : 𝓢(E3,ℂ)) {t : ℝ} (ht : 0<t) :
    heatPair (𝓕 f) t = t^(-(3/2:ℝ)) • heatPair f t⁻¹ := by
  let g : E3 → ℂ := fun x => heat t x
  have hg : Integrable g := by
    simpa [g,heat_eq_cexp] using
      (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b:=((π*t:ℝ):ℂ))
        (by simpa using (mul_pos Real.pi_pos ht)) 0 (0:E3))
  calc
    _ = ∫ x : E3, g x * (𝓕 (f:E3→ℂ)) x := by simp [heatPair,g,Complex.real_smul,SchwartzMap.fourier_coe]
    _ = ∫ x : E3, (𝓕 g) x * f x := by
      simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L:=innerₗ E3)
        Real.continuous_fourierChar continuous_inner hg f.integrable).symm
    _ = _ := by
      rw [heatPair,← integral_smul]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        dsimp only [g]; rw [heat_fourier ht]; simp [Complex.real_smul,mul_assoc]

lemma mellin_reciprocal (s : ℝ) (F : ℝ→ℂ) :
    (∫ t in Ioi 0, (t^(s-1)*t^(-(3/2:ℝ))) • F t⁻¹) =
      ∫ t in Ioi 0, t^(3/2-s-1) • F t := by
  rw [← integral_comp_rpow_Ioi (fun t : ℝ => t^(3/2-s-1) • F t) (p:=(-1:ℝ)) (by norm_num)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [smul_smul,abs_neg,abs_one,one_mul,← Real.rpow_mul ht.le,← Real.rpow_add ht,
    ← Real.rpow_add ht,Real.rpow_neg_one]
  congr 2
  ring

/-- Exact momentum-space coefficient for the mathlib Fourier convention
    exp(-2πi x·ξ). The exponent in the transformed power is 2s-3. -/
def coefficient (s : ℝ) : ℝ := π^(2*s-3/2)*Real.Gamma (3/2-s)/Real.Gamma s

theorem fourier_pair {s : ℝ} (hs : 0<s) (hs' : s<3/2) (f : 𝓢(E3,ℂ)) :
    pair s (𝓕 f) = coefficient s • pair (3/2-s) f := by
  have hdual : 0<3/2-s := by linarith
  have hf : mellinFactor s • pair s (𝓕 f) = mellinFactor (3/2-s) • pair (3/2-s) f := by
    rw [pair_mellin hs hs',pair_mellin hdual (by linarith)]
    calc
      _ = ∫ t in Ioi 0, (t^(s-1)*t^(-(3/2:ℝ))) • heatPair f t⁻¹ := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        dsimp only
        rw [heatPair_fourier f ht,mul_smul]
      _ = _ := mellin_reciprocal _ _
  have hm : 0<mellinFactor s := mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos hs)
  have hcoeff : (mellinFactor s)⁻¹*mellinFactor (3/2-s) = coefficient s := by
    unfold mellinFactor coefficient
    rw [mul_inv_rev,← Real.rpow_neg Real.pi_pos.le]
    rw [show (2*s-3/2) = -(-s) + -(3/2-s) by ring,Real.rpow_add Real.pi_pos]
    ring
  simpa only [← mul_smul,inv_mul_cancel₀ hm.ne',one_smul,hcoeff] using
    congrArg ((mellinFactor s)⁻¹ • ·) hf


open scoped NNReal ENNReal in
def density (s : ℝ) (x : E3) : ℝ≥0 := ⟨power s x,power_nonneg s x⟩

lemma density_measurable (s : ℝ) : Measurable (density s) := (power_measurable s).nnreal_mk

open scoped NNReal ENNReal in
def rieszMeasure (s : ℝ) : Measure E3 := volume.withDensity (fun x => (density s x:ℝ≥0∞))

lemma measure_temperate {s : ℝ} (hs : 0<s) (hs' : s<3/2) : (rieszMeasure s).HasTemperateGrowth := by
  constructor
  refine ⟨4,(integrable_withDensity_iff_integrable_coe_smul (density_measurable s)).mpr ?_⟩
  apply integrable_power_mul hs hs' (C:=1)
  · exact integrable_one_add_norm (by norm_num [E3])
  · intro x; positivity
  · intro x
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by norm_num)

/-- The canonical Riesz power as an actual tempered distribution, not just a
    formal pairing or pointwise Fourier transform of a non-L¹ function. -/
def distribution {s : ℝ} (hs : 0<s) (hs' : s<3/2) : 𝓢'(E3,ℂ) :=
  letI := measure_temperate hs hs'
  (rieszMeasure s).toTemperedDistribution

theorem distribution_apply {s : ℝ} (hs : 0<s) (hs' : s<3/2) (f : 𝓢(E3,ℂ)) :
    distribution hs hs' f = pair s f := by
  change (∫ x, f x ∂rieszMeasure s) = _
  unfold rieszMeasure pair
  rw [integral_withDensity_eq_integral_smul (density_measurable s)]
  rfl

/-- Distributional Fourier transform of the CFT₃ two-point power. -/
theorem fourier_distribution {s : ℝ} (hs : 0<s) (hs' : s<3/2) :
    𝓕 (distribution hs hs') =
      coefficient s • distribution (s:=3/2-s) (by linarith) (by linarith) := by
  ext f
  change distribution hs hs' (𝓕 f) =
    coefficient s • distribution (s:=3/2-s) (by linarith) (by linarith) f
  simpa only [distribution_apply] using fourier_pair hs hs' f

/-- Link to the solver for the finite scalar-primary Ward equations. These
    equations determine a separated function; here it is extended canonically
    as a locally integrable density, not by inserting diagonal contact terms. -/
theorem ward_position_eq {F : ℝ→ℝ} {s : ℝ} (hf : Hom2 F s s) {x : E3} (hx : x≠0) :
    F (logSep x 0) = F 0*power s x := by
  rw [two_classify hf,logSep,dist_zero_right,power,Real.rpow_def_of_pos (norm_pos_iff.mpr hx),mul_comm (F 0)]
  congr 2
  ring

theorem fourier_ward_twoPoint {F : ℝ→ℝ} {s : ℝ} (hF : Hom2 F s s)
    (hs : 0<s) (hs' : s<3/2) (f : 𝓢(E3,ℂ)) :
    (∫ x : E3, F (logSep x 0) • (𝓕 f) x) = (F 0*coefficient s) • pair (3/2-s) f := by
  calc
    _ = F 0 • pair s (𝓕 f) := by
      rw [pair,← integral_smul]
      apply integral_congr_ae
      filter_upwards [volume.ae_ne (0:E3)] with x hx
      rw [ward_position_eq hF hx,mul_smul]
    _ = _ := by rw [fourier_pair hs hs',mul_smul]

end AdS4CFT3.CFT.Riesz
