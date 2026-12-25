import AdS4CFT3.BarnesProfile
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! # A genuine Mellin–Barnes integral with conjugate Gamma pairs
The Fourier inversion of the two logistic powers gives the symmetric first
Barnes lemma needed at the physical stress-tensor scalar pole. Positivity
and integrability hold for all real a,b>0, not a formal contour identity. -/
namespace AdS4CFT3.BarnesIntegral
open Real MeasureTheory Set Filter FourierTransform Oscillatory MassGas BarnesProfile
open scoped Topology FourierTransform RealInnerProductSpace ComplexConjugate
noncomputable section

theorem transform {a:ℝ} (ha:0<a) (ξ:ℝ) : 𝓕 (fC a) ξ=pair a (-2*π*ξ) :=by
  rw [Real.fourier_eq',←fourier_pair ha]
  apply integral_congr_ae (.of_forall ?_);intro x
  rw [smul_eq_mul,mul_comm,char]
  congr 3;rw [Real.inner_apply];ring

theorem int_f {a:ℝ} (ha:0<a) : Integrable (fC a) :=(integrable_f ha).ofReal
theorem cont_f (a:ℝ) : Continuous (fC a):=Complex.continuous_ofReal.comp (continuous_f a)

theorem int_ft {a:ℝ} (ha:0<a) : Integrable (𝓕 (fC a)) :=by
  let A:=Gamma (a+1)^2/(Gamma (2*a)*a^2)
  have hg:0<Gamma (2*a):=Gamma_pos_of_pos (by positivity)
  have hc:Continuous (𝓕 (fC a)):=VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ (int_f ha)
  have hn:-2*π/a≠0:=by positivity
  apply ((integrable_inv_one_add_sq.comp_mul_left' hn).const_mul A).mono' hc.aestronglyMeasurable
  apply Eventually.of_forall;intro ξ
  rw [transform ha,pair_norm ha]
  refine (div_le_div_of_nonneg_right (gamma_decay ha _) hg.le).trans_eq ?_
  change _=A*(1+(-2*π/a*ξ)^2)⁻¹
  dsimp only [A]
  field_simp [ha.ne',hg.ne'] <;> ring

theorem even (a x:ℝ):fC a (-x)=fC a x:=by
  unfold fC f;congr 2;rw [logistic,logistic,←sigmoid_neg,neg_neg,←sigmoid_neg];ring

theorem double {a:ℝ} (ha:0<a) (x:ℝ) : 𝓕 (𝓕 (fC a)) x=fC a x :=by
  have h:=congrFun ((cont_f a).fourierInv_fourier_eq (int_f ha) (int_ft ha)) (-x)
  rw [Real.fourierInv_eq_fourier_neg,neg_neg,even] at h
  exact h

theorem parseval {a b:ℝ} (ha:0<a) (hb:0<b) :
    (∫ξ:ℝ,𝓕 (fC a) ξ * 𝓕 (fC b) ξ)=∫x:ℝ,fC (a+b) x :=by
  have h : (∫ξ:ℝ,𝓕 (fC a) ξ * 𝓕 (fC b) ξ)=∫x:ℝ,fC a x*𝓕 (𝓕 (fC b)) x :=by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L:=innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner (int_f ha) (int_ft hb)
  rw [h];apply integral_congr_ae (.of_forall ?_);intro x
  rw [double hb,fC,fC,fC,←Complex.ofReal_mul];congr 1
  exact (Real.rpow_add (logistic_pos x) a b).symm

def gammaPair (a b t:ℝ):ℝ := ‖Complex.Gamma (z a t)‖^2*‖Complex.Gamma (z b t)‖^2
theorem pair_real (a t:ℝ) : pair a t=((‖Complex.Gamma (z a t)‖^2/Gamma (2*a):ℝ):ℂ) :=by
  rw [pair,Complex.Gamma_conj,Complex.mul_conj'];push_cast;rfl

/-- Symmetric Barnes first lemma, with actual unbounded Lebesgue integral. -/
theorem barnes {a b:ℝ} (ha:0<a) (hb:0<b) :
    (1/(2*π))*(∫y:ℝ,gammaPair a b y)=Gamma (2*a)*Gamma (2*b)*Gamma (a+b)^2/Gamma (2*(a+b)) :=by
  have h:=parseval ha hb
  simp_rw [transform ha,transform hb,pair_real,←Complex.ofReal_mul,
    show ∀ξ:ℝ,‖Complex.Gamma (z a (-2*π*ξ))‖^2/Gamma (2*a)*(‖Complex.Gamma (z b (-2*π*ξ))‖^2/Gamma (2*b))
      =gammaPair a b (-2*π*ξ)/(Gamma (2*a)*Gamma (2*b)) by intro ξ;unfold gammaPair;ring] at h
  rw [integral_complex_ofReal,integral_div,Measure.integral_comp_mul_left] at h
  simp only [fC,integral_complex_ofReal,mass (add_pos ha hb),Complex.ofReal_inj] at h
  have ga:Gamma (2*a)≠0:=(Gamma_pos_of_pos (by positivity)).ne'
  have gb:Gamma (2*b)≠0:=(Gamma_pos_of_pos (by positivity)).ne'
  have gab:Gamma (2*(a+b))≠0:=(Gamma_pos_of_pos (by positivity)).ne'
  rw [abs_inv,abs_of_neg (show -2*π<0 by linarith [Real.pi_pos]),neg_mul,neg_neg,smul_eq_mul] at h
  field_simp [ga,gb,gab,Real.pi_ne_zero] at h ⊢
  linear_combination h

theorem quarter : (1/(2*π))*(∫y:ℝ,‖Complex.Gamma (z (1/4) y)‖^4)=π^2 :=by
  have h:=barnes (show (0:ℝ)<1/4 by norm_num) (show (0:ℝ)<1/4 by norm_num)
  simp only [gammaPair,←pow_add] at h
  norm_num [Real.Gamma_one_half_eq,Real.sq_sqrt (Real.pi_pos.le)] at h
  rw [Real.mul_self_sqrt Real.pi_pos.le] at h
  convert h using 1 <;> ring

#print axioms barnes
#print axioms quarter
end
end AdS4CFT3.BarnesIntegral
