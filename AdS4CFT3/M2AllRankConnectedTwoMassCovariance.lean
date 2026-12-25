import AdS4CFT3.M2AllRankOriginalMixedMassObservables
import AdS4CFT3.M2BiflavoredConnectedWardJet
/-! # Connected sphere susceptibility is a single canonical covariance
At the undeformed origin, independent mass parities remove the odd
responses, but do not remove the disconnected product of the separate
two-point functions. The actual double Hessian of log Z is
π²/8 Cov(T²,W) on the positive unit-level Cartan minor. Unlike the raw
mixed derivative this connected susceptibility has no automatic sign.
The real logarithm only needs a nonzero origin, not positivity at finite
FI; the equality never assumes independent color-pair measurements. -/
noncomputable section
open scoped Classical Topology ContDiff
namespace AdS4CFT3.M2AllRankOrdered
open MassGas Oscillatory QuantumGas MeasureTheory Real Filter M2ConnectedMass
variable {N:ℕ}

def physicalRealGrade (N r s:ℕ)(a b:ℝ):ℝ:=(originalGraded N r s a b).re
def rankMass (N:ℕ):ℝ:=∫x:Vec N,minor 1 x
def sphereMoment (N:ℕ)(F:Vec N→ℝ):ℝ:=(∫x:Vec N,minor 1 x*F x)/rankMass N

theorem physicalReal_A_step (N r s:ℕ)(a b:ℝ):
    HasDerivAt (fun u=>physicalRealGrade N r s u b) (physicalRealGrade N r (s+1) a b) a:=by
  let mom:=original_total_has_all_moments N
  have H:DifferentiableAt ℝ (fun u=>originalGraded N r s u b) a:=by
    exact ((integrated_displacement_step mom r s ((1/2)*b) ((-π/2)*a)).differentiableAt.comp a
      (((hasDerivAt_id' a).const_mul (-π/2)).differentiableAt)).const_smul ((-π/2)^s*(1/2:ℝ)^r)
  have d:=congrFun (physical_A_chain_rule N r s 1 b) a
  rw [iteratedDeriv_one] at d
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt a (H.hasDerivAt.congr_deriv d)

theorem physicalReal_B_step (N r s:ℕ)(a b:ℝ):
    HasDerivAt (physicalRealGrade N r s a) (physicalRealGrade N (r+1) s a b) b:=by
  let mom:=original_total_has_all_moments N
  have H:DifferentiableAt ℝ (originalGraded N r s a) b:=by
    exact ((integrated_electric_step mom r s ((1/2)*b) ((-π/2)*a)).differentiableAt.comp b
      (((hasDerivAt_id' b).const_mul (1/2:ℝ)).differentiableAt)).const_smul ((-π/2)^s*(1/2:ℝ)^r)
  have d:=congrFun (physical_B_chain_rule N r s 1 a) b
  rw [iteratedDeriv_one] at d
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt b (H.hasDerivAt.congr_deriv d)

theorem reflected_displacement_grade (N s:ℕ)(a b:ℝ):
    physicalRealGrade N 0 s a (-b)=physicalRealGrade N 0 s a b:=by
  have e:(fun u=>originalGraded N 0 0 u (-b))=(fun u=>originalGraded N 0 0 u b):=
    funext (fun u=>by simpa only [physical_empty_grade] using (two_mass_reflection_chambers N u b).2.1)
  have h:=congrArg (fun f:ℝ→ℂ=>iteratedDeriv s f a) e
  simp only [physical_A_chain_rule,Nat.zero_add] at h
  exact congrArg Complex.re h

theorem real_sphere_origin (N:ℕ):physicalRealGrade N 0 0 0 0=rankMass N/(N.factorial:ℝ):=by
  have h(x:Vec N):mixedDensity 0 0 0 0 x=(minor 1 x:ℂ):=by
    simp [mixedDensity,gasWeight,twist,char,weight_at_zero_degree,zero_mask]
  simp only [physicalRealGrade,originalGraded,pow_zero,one_mul,one_smul,mul_zero,mixedSource,h,integral_complex_ofReal]
  rw [←Complex.ofReal_natCast,←Complex.ofReal_inv,←Complex.ofReal_mul,Complex.ofReal_re];unfold rankMass;ring

theorem real_charge_Hessian (N:ℕ):physicalRealGrade N 2 0 0 0=
    -(1/(4*(N.factorial:ℝ)))*(∫x:Vec N,minor 1 x*(total x)^2):=by
  have h(x:Vec N):mixedDensity 2 0 0 0 x= -((minor 1 x*(total x)^2:ℝ):ℂ):=by
    simp only [mixedDensity,gasWeight,twist,char,phaseCharge,weight_at_zero_degree,zero_mask,Complex.ofReal_one,
      neg_zero,zero_mul,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,mul_one,mul_pow,Complex.I_sq]
    push_cast;ring
  simp only [physicalRealGrade,originalGraded,mul_zero,mixedSource,h,integral_neg,integral_complex_ofReal,Complex.real_smul]
  push_cast;norm_num [Complex.mul_re,Complex.inv_re,Complex.normSq_apply] <;>ring

theorem real_contact_Hessian (N:ℕ):physicalRealGrade N 0 2 0 0=
    -(π^2/(2*(N.factorial:ℝ)))*(∫x:Vec N,minor 1 x*quadraticWick x):=by
  have h(x:Vec N):mixedDensity 0 2 0 0 x=((-2*(minor 1 x*quadraticWick x):ℝ):ℂ):=by
    simp only [mixedDensity,gasWeight,twist,char,two_contacts_are_original,pow_zero,one_mul,neg_zero,zero_mul,
      Complex.ofReal_zero,zero_mul,Complex.exp_zero];push_cast;ring
  simp only [physicalRealGrade,originalGraded,mul_zero,mixedSource,h,integral_complex_ofReal,integral_const_mul,Complex.real_smul]
  push_cast;norm_num [Complex.mul_re,Complex.inv_re,Complex.normSq_apply] <;>ring_nf
  norm_num [←Complex.ofReal_pow,Complex.mul_re] <;>ring

theorem full_original_connected_mass (N:ℕ)(nz:rankMass N≠0):
    deriv (deriv (fun b=>deriv (deriv (fun a=>Real.log ((canonicalTwoMass N a b).re))) 0)) 0=
      π^2/8*(sphereMoment N (fun x=>(total x)^2*quadraticWick x)-
        sphereMoment N (fun x=>(total x)^2)*sphereMoment N quadraticWick):=by
  let J:=physicalRealGrade N
  have z:J 0 0 0 0≠0:=by dsimp [J];rw [real_sphere_origin];exact div_ne_zero nz (by exact_mod_cast Nat.factorial_ne_zero N)
  have A(a b:ℝ):J 0 0 (-a) b=J 0 0 a b:=by
    simp only [J,physicalRealGrade,physical_empty_grade,(two_mass_reflection_chambers N a b).1]
  have B:=connected_22_of_even (J 0 0) (J 1 0 0) (J 2 0 0) (J 1 2 0) (J 2 2 0) (J 0 1) (J 0 2)
    (physicalReal_A_step N 0 0) (fun b=>physicalReal_A_step N 0 1 0 b)
    (physicalReal_B_step N 0 0 0) (physicalReal_B_step N 1 0 0 0)
    (physicalReal_B_step N 0 2 0) (physicalReal_B_step N 1 2 0 0) A
    (reflected_displacement_grade N 0 0) (reflected_displacement_grade N 2 0) z
  have lhs:deriv (deriv (fun b=>deriv (deriv (fun a=>Real.log ((canonicalTwoMass N a b).re))) 0)) 0=
      J 2 2 0 0/J 0 0 0 0-J 0 2 0 0*(J 2 0 0 0/(J 0 0 0 0)^2):=by
    simpa only [J,physicalRealGrade,physical_empty_grade] using B
  rw [lhs];dsimp only [J];rw [real_sphere_origin,real_charge_Hessian,real_contact_Hessian]
  simp only [physicalRealGrade,positive_mass_mixed_fourth_raw,Complex.ofReal_re,sphereMoment]
  simp_rw [mul_assoc];field_simp [nz,Nat.factorial_ne_zero] <;>ring

#print axioms real_charge_Hessian
#print axioms full_original_connected_mass
end AdS4CFT3.M2AllRankOrdered

