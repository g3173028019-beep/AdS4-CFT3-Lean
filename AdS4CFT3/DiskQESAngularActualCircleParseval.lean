import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Genuine real full-circle Parseval theorem for measured physical slices
For an actual square-integrable real function on the
physical angle interval (0,2π], define unnormalized
real cosine and sine moments at signed integer frequency.
Mathlib's actual AddCircle Fourier L² Parseval theorem
is transferred to these very measured real moments,
including the exact 2π normalization. No assumed
Fourier completeness or artificial orthogonality axiom
is introduced. Integer indexing retains both ±n
channels, with the zero sine channel exactly zero.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular

def circleRealCosMoment (f : ℝ→ℝ) (m : ℤ) : ℝ:=
  ∫φ in Ioc (0:ℝ) (2*π),f φ*cos ((m:ℝ)*φ)

def circleRealSinMoment (f : ℝ→ℝ) (m : ℤ) : ℝ:=
  ∫φ in Ioc (0:ℝ) (2*π),f φ*sin ((m:ℝ)*φ)

def circleFourierIntegrand (f : ℝ→ℝ) (m : ℤ) (φ : ℝ) : ℂ :=
  Complex.exp (((-(m:ℝ)*φ:ℝ):ℂ)*Complex.I)*(f φ:ℂ)

def circleComplexCoefficient (f : ℝ→ℝ) (m : ℤ) : ℂ :=
  (1/(2*π):ℝ) • (∫φ in Ioc (0:ℝ) (2*π),circleFourierIntegrand f m φ)

theorem circle_fourier_mode_two_pi (m : ℤ) (φ : ℝ):
    AddCircle.fourier m (φ : AddCircle (2*π))=Complex.exp ((((m:ℝ)*φ:ℝ):ℂ)*Complex.I) := by
  rw [AddCircle.fourier_coe_apply]
  congr 1
  push_cast
  have N:(π:ℂ)≠0:=by exact_mod_cast pi_ne_zero
  field_simp [N] <;>ring

theorem actual_circle_complex_coefficient_eq_mathlib (f : ℝ→ℝ) (m : ℤ):
    circleComplexCoefficient f m=AddCircle.fourierCoeffOn (show (0:ℝ)<2*π by positivity) (fun φ=>(f φ:ℂ)) m := by
  rw [AddCircle.fourierCoeffOn_eq_integral,sub_zero,intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*π)]
  unfold circleComplexCoefficient
  apply congrArg (fun z:ℂ=>(1/(2*π):ℝ) • z)
  apply setIntegral_congr_fun measurableSet_Ioc
  intro φ T
  change circleFourierIntegrand f m φ=AddCircle.fourier (-m) (φ:AddCircle (2*π)) • (f φ:ℂ)
  rw [circle_fourier_mode_two_pi,smul_eq_mul]
  unfold circleFourierIntegrand
  push_cast
  ring_nf

theorem actual_circle_fourier_integrand_integrable {f : ℝ→ℝ}
    (I : MemLp f 2 (volume.restrict (Ioc (0:ℝ) (2*π)))) (m : ℤ):
    Integrable (circleFourierIntegrand f m) (volume.restrict (Ioc (0:ℝ) (2*π))) := by
  let μ:=volume.restrict (Ioc (0:ℝ) (2*π))
  letI : IsFiniteMeasure μ:=by unfold μ;infer_instance
  have Z:MemLp (fun t=>(f t:ℂ)) 2 μ:=I.ofReal
  have A:Integrable (fun t=>(f t:ℂ)) μ:=Z.integrable (by norm_num)
  have C:Continuous (fun t:ℝ=>Complex.exp (((-(m:ℝ)*t:ℝ):ℂ)*Complex.I)):=by fun_prop
  apply A.norm.mono' (C.aestronglyMeasurable.mul Z.aestronglyMeasurable)
  exact ae_of_all _ fun t=>by
    change ‖circleFourierIntegrand f m t‖≤‖(f t:ℂ)‖
    unfold circleFourierIntegrand
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]

theorem actual_circle_coefficient_real_imag {f : ℝ→ℝ}
    (I : MemLp f 2 (volume.restrict (Ioc (0:ℝ) (2*π)))) (m : ℤ):
    (circleComplexCoefficient f m).re=circleRealCosMoment f m/(2*π) ∧
    (circleComplexCoefficient f m).im= -circleRealSinMoment f m/(2*π) := by
  let g:=circleFourierIntegrand f m
  have G:=actual_circle_fourier_integrand_integrable I m
  have ER:=integral_re G
  have EI:=integral_im G
  change (∫t in Ioc (0:ℝ) (2*π),(g t).re)=(∫t in Ioc (0:ℝ) (2*π),g t).re at ER
  change (∫t in Ioc (0:ℝ) (2*π),(g t).im)=(∫t in Ioc (0:ℝ) (2*π),g t).im at EI
  constructor
  · unfold circleComplexCoefficient circleRealCosMoment
    rw [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    change (1/(2*π))*(∫t in Ioc (0:ℝ) (2*π),g t).re=(∫t in Ioc (0:ℝ) (2*π),f t*cos ((m:ℝ)*t))/(2*π)
    rw [←ER]
    have J:(∫t in Ioc (0:ℝ) (2*π),(g t).re)=∫t in Ioc (0:ℝ) (2*π),f t*cos ((m:ℝ)*t):=by
      apply integral_congr_ae
      exact ae_of_all _ fun t=>by
        change (Complex.exp (((-(m:ℝ)*t:ℝ):ℂ)*Complex.I)*(f t:ℂ)).re=f t*cos ((m:ℝ)*t)
        rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.exp_ofReal_mul_I_re]
        rw [neg_mul,cos_neg];ring
    rw [J];ring
  · unfold circleComplexCoefficient circleRealSinMoment
    rw [Complex.real_smul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    change (1/(2*π))*(∫t in Ioc (0:ℝ) (2*π),g t).im= -(∫t in Ioc (0:ℝ) (2*π),f t*sin ((m:ℝ)*t))/(2*π)
    rw [←EI,←integral_neg]
    have J:(∫t in Ioc (0:ℝ) (2*π),(g t).im)=∫t in Ioc (0:ℝ) (2*π),-(f t*sin ((m:ℝ)*t)):=by
      apply integral_congr_ae
      exact ae_of_all _ fun t=>by
        change (Complex.exp (((-(m:ℝ)*t:ℝ):ℂ)*Complex.I)*(f t:ℂ)).im= -(f t*sin ((m:ℝ)*t))
        rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,Complex.exp_ofReal_mul_I_im]
        rw [neg_mul,sin_neg];ring
    rw [J];ring

theorem actual_circle_real_parseval {f : ℝ→ℝ}
    (I : MemLp f 2 (volume.restrict (Ioc (0:ℝ) (2*π)))):
    HasSum (fun m:ℤ=>(circleRealCosMoment f m)^2+(circleRealSinMoment f m)^2)
      ((2*π)*(∫φ in Ioc (0:ℝ) (2*π),(f φ)^2)) := by
  have E:=AddCircle.hasSum_sq_fourierCoeffOn (show (0:ℝ)<2*π by positivity) (I.ofReal (K:=ℂ))
  have E0:=E.const_smul ((2*π)^2)
  have J:(fun m:ℤ=>(2*π)^2*‖AddCircle.fourierCoeffOn (show (0:ℝ)<2*π by positivity) (fun φ=>(f φ:ℂ)) m‖^2)=
    fun m=>(circleRealCosMoment f m)^2+(circleRealSinMoment f m)^2:=by
      funext m
      rw [←actual_circle_complex_coefficient_eq_mathlib,Complex.sq_norm,Complex.normSq_apply]
      obtain ⟨R,S⟩:=actual_circle_coefficient_real_imag I m
      rw [R,S]
      field_simp [pi_ne_zero] <;>ring
  have E1:=E0.congr_fun (fun m=>by
    change (circleRealCosMoment f m)^2+(circleRealSinMoment f m)^2=
      (2*π)^2*‖AddCircle.fourierCoeffOn (show (0:ℝ)<2*π by positivity) (fun φ=>(f φ:ℂ)) m‖^2
    exact (congrFun J m).symm)
  have C:(∫φ in (0:ℝ)..2*π,‖(f φ:ℂ)‖^2)=∫φ in Ioc (0:ℝ) (2*π),(f φ)^2:=by
    rw [intervalIntegral.integral_of_le (by positivity)]
    apply setIntegral_congr_fun measurableSet_Ioc
    exact fun φ _=>by rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have K:(2*π)^2 • ((2*π-0)⁻¹ • (∫φ in (0:ℝ)..2*π,‖(f φ:ℂ)‖^2))=
      (2*π)*(∫φ in Ioc (0:ℝ) (2*π),(f φ)^2):=by
    rw [sub_zero,smul_eq_mul,smul_eq_mul,C]
    field_simp [pi_ne_zero] <;>ring
  exact K ▸ E1

#print axioms actual_circle_real_parseval
end AdS4CFT3.DiskQES.Angular
