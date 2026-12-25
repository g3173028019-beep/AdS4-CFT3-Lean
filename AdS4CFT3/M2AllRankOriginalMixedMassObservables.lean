import AdS4CFT3.M2AllRankMixedMirrorWard
import AdS4CFT3.M2AllRankTwoFlavorOriginalDictionary
import AdS4CFT3.M2TwoMassLaplaceStrip
/-! # Mixed mass observables of the original two-node ABJM S³ integral
At fixed finite rank and unit level there is no remaining moment hypothesis.
All partial derivatives act on the genuine Abel limit, not on an assumed
analytic continuation of a singly deformed answer. A physical mA derivative
is −π/2 times a displacement derivative, a physical mB derivative is half
an electric-charge derivative. The charge-square / colored two-point
correlation and both separate Hessians therefore use one probability law. -/
noncomputable section
open scoped Classical ContDiff Topology
namespace AdS4CFT3.M2AllRankOrdered
open MassGas Oscillatory QuantumGas MeasureTheory Real Filter
variable {N:ℕ}

theorem original_total_has_all_moments (N:ℕ):nativeMomentCondition N:=
  fun r=>bare_Fourier_charge_moments (by decide:0<1) N r

def originalGraded (N r s:ℕ)(a b:ℝ):ℂ:=
    (((-π/2)^s*(1/2:ℝ)^r):ℝ) • mixedSource N r s ((1/2)*b) ((-π/2)*a)

theorem physical_empty_grade (N:ℕ)(a b:ℝ):originalGraded N 0 0 a b=canonicalTwoMass N a b:=by
  rw [originalGraded,original_zero_mixed_grade,canonicalTwoMass,pow_zero,pow_zero,mul_one,one_smul]
  congr 1 <;>ring

theorem physical_A_chain_rule (N r s d:ℕ)(b:ℝ):
    iteratedDeriv d (fun a=>originalGraded N r s a b)=(fun a=>originalGraded N r (s+d) a b):=by
  let mom:=original_total_has_all_moments N
  have smooth:ContDiff ℝ d (mixedSource N r s ((1/2)*b)):= (matter_slice_smooth mom r s _).of_le
    (by exact_mod_cast (le_top:(d:WithTop ℕ)≤⊤))
  funext a
  simp only [originalGraded,iteratedDeriv_fun_const_smul_field,iteratedDeriv_comp_const_smul smooth (-π/2),
    every_thermal_partial mom,smul_smul,pow_add]
  congr 1;ring

theorem physical_B_chain_rule (N r s d:ℕ)(a:ℝ):
    iteratedDeriv d (originalGraded N r s a)=originalGraded N (r+d) s a:=by
  let mom:=original_total_has_all_moments N
  have smooth:ContDiff ℝ d (fun z=>mixedSource N r s z ((-π/2)*a)):= (electric_slice_smooth mom r s _).of_le
    (by exact_mod_cast (le_top:(d:WithTop ℕ)≤⊤))
  funext b
  change iteratedDeriv d (fun v=>(((-π/2)^s*(1/2:ℝ)^r):ℝ) •
    (fun z=>mixedSource N r s z ((-π/2)*a)) ((1/2)*v)) b=_
  simp only [originalGraded,iteratedDeriv_fun_const_smul_field,iteratedDeriv_comp_const_smul smooth (1/2),
    every_electric_partial mom,smul_smul,pow_add]
  congr 1;ring

theorem full_microscopic_bimass_Ward (N r s:ℕ)(a b:ℝ):
    iteratedDeriv r (fun v=>iteratedDeriv s (fun u=>canonicalTwoMass N u v) a) b=originalGraded N r s a b ∧
    iteratedDeriv s (fun u=>iteratedDeriv r (canonicalTwoMass N u) b) a=originalGraded N r s a b:=by
  have eq:canonicalTwoMass N=originalGraded N 0 0:=funext (fun a=>funext (fun b=>(physical_empty_grade N a b).symm))
  rw [eq];simp only [physical_A_chain_rule,physical_B_chain_rule,Nat.zero_add,and_self]

theorem true_graded_mass_exchange (N r s:ℕ)(a b:ℝ):
    originalGraded N r s a b=originalGraded N s r b a:=by
  have h:=full_swap_of_microscopic_moments (original_total_has_all_moments N) r s ((1/2)*b) ((-π/2)*a)
  rw [show (-1/π)*((-π/2)*a)=(1/2)*a by field_simp [pi_pos.ne'] <;>ring,
    show -π*((1/2)*b)=(-π/2)*b by ring] at h
  unfold originalGraded;rw [h,smul_smul]
  congr 1
  calc
    _=(((-π/2)*(-1/π))^s)*(((1/2:ℝ)*(-π))^r):=by rw [mul_pow,mul_pow];ring
    _= _:=by rw [show (-π/2)*(-1/π)=1/2 by field_simp [pi_pos.ne'] <;>ring,
                   show (1/2:ℝ)*(-π)= -π/2 by ring];ring

theorem positive_mass_mixed_fourth_raw (N:ℕ):
    originalGraded N 2 2 0 0=((π^2/(8*(N.factorial:ℝ))*
      (∫x:Vec N,minor 1 x*(total x)^2*quadraticWick x):ℝ):ℂ):=by
  simp only [originalGraded,mul_zero,mixed22_sphere_measure,Complex.real_smul]
  push_cast;ring

theorem actual_origin_four_mixed (N:ℕ):
    0≤(iteratedDeriv 2 (fun b=>iteratedDeriv 2 (fun a=>canonicalTwoMass N a b) 0) 0).re:=by
  rw [(full_microscopic_bimass_Ward N 2 2 0 0).1,positive_mass_mixed_fourth_raw,Complex.ofReal_re]
  apply mul_nonneg (by positivity)
  exact integral_nonneg (fun x=>mul_nonneg (mul_nonneg (minor_bounds (k:=1) (by decide) x).1 (sq_nonneg _))
    (zeromass_thermal_quad_nonnegative x))

#print axioms full_microscopic_bimass_Ward
#print axioms actual_origin_four_mixed
end AdS4CFT3.M2AllRankOrdered

