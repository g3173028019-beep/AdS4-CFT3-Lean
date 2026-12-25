import AdS4CFT3.M2AllRankMixedChargeContacts
import AdS4CFT3.M2AllRankOriginalTwoSourceMirror
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
/-! # Electric/matter reciprocity of all mixed local two-mass Ward moments
Mirror symmetry interchanges a charge insertion and a matter-contact
derivative, with the angular factors (−π)^r(−1/π)^s fixed by the
original Fourier calculation. At zero sources the double susceptibility
is twice the unnormalized positive expectation of T² W, where W is the
original quadratic color contraction. It does not factor into the
separate susceptibilities. -/
noncomputable section
open scoped Classical Topology ContDiff
namespace AdS4CFT3.M2AllRankOrdered
open Finset Oscillatory QuantumGas MassGas MeasureTheory Real Filter
variable {N:ℕ}

theorem electric_slice_smooth (mom:nativeMomentCondition N)(r s:ℕ)(b:ℝ):
    ContDiff ℝ ∞ (fun ζ=>mixedSource N r s ζ b):=by
  apply contDiff_of_differentiable_iteratedDeriv;intro d _
  rw [every_electric_partial mom]
  exact fun ζ=>(integrated_electric_step mom _ s ζ b).differentiableAt

theorem matter_slice_smooth (mom:nativeMomentCondition N)(r s:ℕ)(ζ:ℝ):
    ContDiff ℝ ∞ (mixedSource N r s ζ):=by
  apply contDiff_of_differentiable_iteratedDeriv;intro d _
  rw [every_thermal_partial mom]
  exact fun b=>(integrated_displacement_step mom r _ ζ b).differentiableAt

theorem exact_thermal_to_electric (mom:nativeMomentCondition N)(s:ℕ)(ζ b:ℝ):
    mixedSource N 0 s ζ b=(-1/π:ℝ)^s • mixedSource N s 0 ((-1/π)*b) (-π*ζ):=by
  have e:mixedSource N 0 0 ζ=(fun t=>mixedSource N 0 0 ((-1/π)*t) (-π*ζ)):=by
    funext t;rw [original_zero_mixed_grade,original_zero_mixed_grade,actual_two_source_mirror N ζ t]
    congr 2;ring
  have h:=congrArg (fun f:ℝ→ℂ=>iteratedDeriv s f b) e
  have hs:ContDiff ℝ s (fun v=>mixedSource N 0 0 v (-π*ζ)):= (electric_slice_smooth mom 0 0 _).of_le
    (by exact_mod_cast (le_top:(s:WithTop ℕ)≤⊤))
  simpa only [every_thermal_partial mom,iteratedDeriv_comp_const_smul hs (-1/π),
    every_electric_partial mom,Nat.zero_add] using h

theorem full_swap_of_microscopic_moments (mom:nativeMomentCondition N)(r s:ℕ)(ζ b:ℝ):
    mixedSource N r s ζ b=
      ((-1/π:ℝ)^s*(-π)^r) • mixedSource N s r ((-1/π)*b) (-π*ζ):=by
  have e:(fun z=>mixedSource N 0 s z b)=
      (fun z=>(-1/π:ℝ)^s • mixedSource N s 0 ((-1/π)*b) (-π*z)):=funext (fun z=>exact_thermal_to_electric mom s z b)
  have h:=congrArg (fun f:ℝ→ℂ=>iteratedDeriv r f ζ) e
  have hs:ContDiff ℝ r (mixedSource N s 0 ((-1/π)*b)):= (matter_slice_smooth mom s 0 _).of_le
    (by exact_mod_cast (le_top:(r:WithTop ℕ)≤⊤))
  simpa only [every_electric_partial mom,iteratedDeriv_fun_const_smul_field,iteratedDeriv_comp_const_smul hs (-π),
    every_thermal_partial mom,Nat.zero_add,smul_smul] using h

theorem two_contacts_are_original (x:Vec N):weightedContact 2 0 x= -2*quadraticWick x:=by
  have h:=congrFun (microscopic_all_orders (N:=N) 2 x) 0
  have e:deriv (fun b=>mirrorMask b x)=(fun b=>maskFirst b x):=funext (fun b=>(true_mask_first b x).deriv)
  rw [iteratedDeriv_eq_iterate] at h
  change deriv (deriv (fun b=>mirrorMask b x)) 0=_ at h
  rwa [e,(true_mask_second 0 x).deriv,(genuine_Hessian_equals_Wick x).2,eq_comm] at h

theorem charge_square_readout (x:Vec N):phaseCharge x^2= -((total x:ℂ)^2):=by
  rw [phaseCharge,mul_pow,Complex.I_sq,neg_sq];ring

theorem positive_double_susceptibility_integrand (x:Vec N):
    mixedDensity 2 2 0 0 x=((2*(minor 1 x*(total x)^2*quadraticWick x):ℝ):ℂ):=by
  rw [mixedDensity,charge_square_readout,two_contacts_are_original]
  simp only [gasWeight,twist,char,neg_zero,zero_mul,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul]
  push_cast;ring

theorem mixed22_sphere_measure:
    mixedSource N 2 2 0 0=((2/(N.factorial:ℝ)*(∫x:Vec N,minor 1 x*(total x)^2*quadraticWick x):ℝ):ℂ):=by
  unfold mixedSource
  simp_rw [positive_double_susceptibility_integrand,integral_complex_ofReal,integral_const_mul]
  push_cast;ring

theorem zeromass_thermal_quad_nonnegative (x:Vec N):0≤quadraticWick x:=by
  rw [quadratic_integrand];positivity

theorem mixed_response_is_real_positive_semidefinite:
    0≤(mixedSource N 2 2 0 0).re:=by
  rw [mixed22_sphere_measure,Complex.ofReal_re]
  apply mul_nonneg (by positivity)
  exact integral_nonneg (fun x=>mul_nonneg (mul_nonneg (minor_bounds (k:=1) (by decide) x).1 (sq_nonneg _))
    (zeromass_thermal_quad_nonnegative x))

#print axioms full_swap_of_microscopic_moments
#print axioms mixed22_sphere_measure
end AdS4CFT3.M2AllRankOrdered
