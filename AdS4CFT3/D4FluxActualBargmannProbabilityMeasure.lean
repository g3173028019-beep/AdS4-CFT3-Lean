import AdS4CFT3.D4FluxActualComplexGaussianMonomialMoments
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # Actual normalized complex Gaussian free-oscillator measure

Normalize the genuine Lebesgue Gaussian by π. The resulting
measure has total mass one, and every holomorphic monomial pair
is integrable with exact diagonal factorial overlap. This
supplies the actual probability measure for the product
of independent Cartesian diagonal oscillators; it is not
a model of ABJM's full interacting radial Jacobian. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualBargmannProbabilityMeasure
open MeasureTheory
open scoped ComplexConjugate NNReal ENNReal
open D4FluxActualComplexGaussianMonomialMoments (kernel kernel_integrable gaussian_monomial_overlap)
def density (z:ℂ):ℝ≥0:=Real.toNNReal (Real.pi⁻¹*Real.exp (-(‖z‖^2)))
def μ:Measure ℂ:=(volume:Measure ℂ).withDensity (fun z=>(density z:ℝ≥0∞))
theorem density_coe (z:ℂ):(density z:ℝ)=Real.pi⁻¹*Real.exp (-(‖z‖^2)):=by
  rw [density,Real.coe_toNNReal];positivity
theorem density_measurable:Measurable density:=by unfold density;fun_prop
def bare (a b:ℕ) (z:ℂ):ℂ:=conj (z^a)*z^b
theorem density_kernel (a b:ℕ) (z:ℂ):
    density z • bare a b z=(Real.pi:ℂ)⁻¹*kernel a b z:=by
  rw [NNReal.smul_def,Complex.real_smul,density_coe,bare,kernel]
  push_cast
  ring
theorem bare_integrable (a b:ℕ):Integrable (bare a b) μ:=by
  rw [μ,integrable_withDensity_iff_integrable_smul density_measurable]
  simp_rw [density_kernel]
  exact (kernel_integrable a b).const_mul _
theorem bare_overlap (a b:ℕ):
    (∫z:ℂ,bare a b z ∂μ)=if a=b then (a.factorial:ℂ) else 0:=by
  rw [μ,integral_withDensity_eq_integral_smul density_measurable]
  simp_rw [density_kernel]
  rw [integral_const_mul,gaussian_monomial_overlap]
  by_cases H:a=b
  · rw [if_pos H,if_pos H,←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast Real.pi_ne_zero),one_mul]
  · simp [H]
instance gaussian_probability:IsProbabilityMeasure μ:=by
  apply isProbabilityMeasure_iff_real.mpr
  have E:=bare_overlap 0 0
  change (∫z:ℂ,conj (z^0)*z^0 ∂μ)=_ at E
  simp only [pow_zero,map_one,mul_one,if_pos rfl,Nat.factorial_zero,Nat.cast_one,integral_const,
    Complex.real_smul,Complex.ofReal_one,mul_one] at E
  exact_mod_cast E
end AdS4CFT3.D4FluxActualBargmannProbabilityMeasure
#print axioms AdS4CFT3.D4FluxActualBargmannProbabilityMeasure.bare_overlap
#print axioms AdS4CFT3.D4FluxActualBargmannProbabilityMeasure.gaussian_probability
