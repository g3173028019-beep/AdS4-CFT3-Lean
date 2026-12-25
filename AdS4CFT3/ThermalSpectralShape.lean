import AdS4CFT3.ThermalSpectral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Evaluation of the remaining transmission denominator by Euler reflection.
This isolates the thermal sinh factor without imposing any boundary KMS ansatz. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real
open scoped ComplexConjugate
noncomputable section

theorem gamma_thermal_width (ω:ℝ):Real.sinh (Real.pi*ω)*Complex.normSq (Complex.Gamma (1-I*(ω:ℂ)))=Real.pi*ω:=by
  by_cases h:ω=0
  · subst ω;simp
  let z:=I*(ω:ℂ)
  have Z:z≠0:=mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr h)
  have E:conj (1-z)=1+z:=by unfold z;apply Complex.ext <;> simp[Complex.mul_re,Complex.mul_im] <;> ring
  have S:Complex.sin ((Real.pi:ℂ)*z)=(Real.sinh (Real.pi*ω):ℂ)*I:=by
    rw[show (Real.pi:ℂ)*z=((Real.pi*ω:ℝ):ℂ)*I by unfold z;push_cast;ring,Complex.sin_mul_I,Complex.ofReal_sinh]
  have N:((Real.sinh (Real.pi*ω)):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero h))
  have W:((Complex.normSq (Complex.Gamma (1-z)):ℝ):ℂ)=(z*(Real.pi:ℂ))/((Real.sinh (Real.pi*ω):ℂ)*I):=by
    rw[Complex.normSq_eq_conj_mul_self,←Complex.Gamma_conj,E,add_comm 1 z,Complex.Gamma_add_one z Z,mul_assoc,Complex.Gamma_mul_Gamma_one_sub,S];ring
  have D:((Real.sinh (Real.pi*ω)):ℂ)*((Complex.normSq (Complex.Gamma (1-z)):ℝ):ℂ)=(Real.pi:ℂ)*(ω:ℂ):=by rw[W];unfold z;field_simp[N,Complex.I_ne_zero] <;> ring
  exact_mod_cast D

def gammaProfile (s xi ω:ℝ):ℝ:=Complex.normSq (Complex.Gamma (aMode s xi (ω:ℂ)+(s:ℂ)))*Complex.normSq (Complex.Gamma (bMode s xi (ω:ℂ)+(s:ℂ)))

theorem absorption_shape {s:ℝ}(xi ω:ℝ)(hs:0<s)(hS:s<1):
    2*s*(green s xi (ω:ℂ)).im=Real.sinh (Real.pi*ω)/(Real.pi*(Real.Gamma s)^2)*gammaProfile s xi ω:=by
  rw[normalized_absorption xi ω hs hS,transmission_gamma xi ω hs hS,Complex.normSq_div,Complex.normSq_mul,Complex.normSq_mul,Complex.Gamma_ofReal,Complex.normSq_ofReal]
  have H:Complex.normSq (Complex.Gamma (1-I*(ω:ℂ)))≠0:=(Complex.normSq_pos.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp[Complex.mul_re]))).ne'
  have S:Real.Gamma s≠0:=(Real.Gamma_pos_of_pos hs).ne'
  have W:=gamma_thermal_width ω;rw[mul_comm Real.pi ω] at W
  unfold gammaProfile;field_simp[H,S,Real.pi_ne_zero];linear_combination -(Complex.normSq (Complex.Gamma (aMode s xi (ω:ℂ)+(s:ℂ)))*Complex.normSq (Complex.Gamma (bMode s xi (ω:ℂ)+(s:ℂ))))*W

#print axioms absorption_shape
end
end AdS4CFT3.Scalar.Thermal
