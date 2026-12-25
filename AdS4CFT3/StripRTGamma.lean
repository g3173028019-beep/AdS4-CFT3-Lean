import AdS4CFT3.StripRTMinimum
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
/-! # Exact gamma-function normalization of the AdS4 strip.
Use a monotone fourth-power substitution of a convergent integral,
rather than analytic continuation of a divergent area expression. -/
noncomputable section
namespace AdS4CFT3.StripRT
open Real Set MeasureTheory Filter
open scoped Topology

def betaWeight (x:ℝ):ℝ:=x^(-(1/4:ℝ))*(1-x)^(-(1/2:ℝ))

theorem beta_substitution:
    4*widthConstant=∫t in Ioo (0:ℝ) 1,betaWeight t:=by
  have e:=intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f:=fun t:ℝ=>t^4) (f':=fun t=>4*t^3) (g:=betaWeight) (a:=0) (b:=1)
    (by fun_prop) (fun t _=>by simpa using (hasDerivAt_id' t).fun_pow 4)
    (fun t ht=>by
      have h:0<t:=by simpa using ht.1
      positivity)
  simp only [zero_pow (by decide : 4≠0),one_pow] at e
  rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at e
  have id:(∫t in Ioo (0:ℝ) 1,(betaWeight ∘ fun t:ℝ=>t^4) t*(4*t^3))=∫t in Ioo (0:ℝ) 1,4*turnSlope t:=by
    apply setIntegral_congr_fun measurableSet_Ioo;intro t ht
    dsimp [betaWeight,Function.comp_def]
    rw [←Real.rpow_natCast_mul ht.1.le,show ((4:ℕ):ℝ)*(-(1/4:ℝ))= -1 by norm_num,Real.rpow_neg_one,
      Real.rpow_neg (turnPositive ht).le,←Real.sqrt_eq_rpow]
    unfold turnSlope;field_simp [ht.1.ne',(sqrt_pos.mpr (turnPositive ht)).ne'] <;> ring
  rw [id,integral_const_mul] at e
  exact e

theorem beta_weight_complex:
    ((∫t in Ioo (0:ℝ) 1,betaWeight t):ℂ)=Complex.betaIntegral (3/4) (1/2):=by
  unfold Complex.betaIntegral
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo;intro t ht
  change ((betaWeight t:ℝ):ℂ)=_
  unfold betaWeight
  rw [Complex.ofReal_mul,Complex.ofReal_cpow ht.1.le,Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le)]
  push_cast
  norm_num

theorem width_gamma:
    widthConstant=Real.sqrt Real.pi*Real.Gamma (3/4)/Real.Gamma (1/4):=by
  have e:=beta_weight_complex
  have e1:(∫t in Ioo (0:ℝ) 1,(betaWeight t:ℂ))=Complex.ofReal (∫t in Ioo (0:ℝ) 1,betaWeight t):=integral_ofReal
  have E0:Complex.ofReal (4*widthConstant)=Complex.betaIntegral (3/4) (1/2):=by
    rw [beta_substitution];exact e1.symm.trans e
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by norm_num) (by norm_num)] at E0
  have ec:(4*(widthConstant:ℂ))=
      Complex.Gamma (3/4)*Complex.Gamma (1/2)/Complex.Gamma (5/4):=by
    push_cast at E0
    convert E0 using 1 <;>norm_num
  have E:=congrArg Complex.re ec
  rw [show (3/4:ℂ)=((3/4:ℝ):ℂ) by norm_num,
    show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,
    show (5/4:ℂ)=((5/4:ℝ):ℂ) by norm_num,
    Complex.Gamma_ofReal,Complex.Gamma_ofReal,Complex.Gamma_ofReal,←Complex.ofReal_mul,←Complex.ofReal_div] at E
  have H:4*widthConstant=Real.Gamma (3/4)*Real.Gamma (1/2)/Real.Gamma (5/4):=by simpa [Complex.mul_re] using E
  have g:Real.Gamma (5/4)=(1/4)*Real.Gamma (1/4):=by
    rw [show (5/4:ℝ)=1/4+1 by norm_num,Real.Gamma_add_one (by norm_num)]
  rw [Real.Gamma_one_half_eq,g] at H
  have nz:Real.Gamma (1/4)≠0:=(Real.Gamma_pos_of_pos (by norm_num)).ne'
  apply (mul_left_cancel₀ (by norm_num : (4:ℝ)≠0))
  rw [H];field_simp [nz] <;> ring

#print axioms width_gamma
end AdS4CFT3.StripRT
