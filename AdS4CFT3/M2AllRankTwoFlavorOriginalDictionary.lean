import AdS4CFT3.M2TwoDisplacedRegulatorRemoval
import AdS4CFT3.M2AllRankOriginalTwoSourceMirror
import AdS4CFT3.M2AllRankMirroredSourceReality
/-! # The physical two-source dictionary before and after mirror reduction
There are two distinct statements: a finite-N k=1 algebraic mirror
equality of the actual displaced Fermi determinants, and here the Abel
limit of the *original two-node* S³ Chern–Simons/Boltzmann integrand
with both hyperbolic Cauchy determinants displaced. Their absolute
normalizations agree. Unit-level here is essential to the simple
self-mirror interchange; the signed canonical transformation previously
derived for general positive k need not give the same source units. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.M2AllRankOrdered
open MassGas MassGas.TwoSource Oscillatory QuantumGas Real Filter

theorem physical_unit_level_prefactor (N:ℕ):
    originalPref N*(N.factorial:ℂ)*((π/csLevel 1:ℝ):ℂ)^N=(N.factorial:ℂ)⁻¹:=by
  have eq:=norm_cancel (n:=N) (by decide:0<1)
  have nz:2*(π:ℂ)≠0:=mul_ne_zero (by norm_num) (by exact_mod_cast pi_pos.ne')
  simpa only [Nat.cast_one,mul_one,←mul_pow,inv_mul_cancel₀ nz,one_pow] using eq

theorem actual_original_double_localization (N:ℕ)(t d:ℝ):
    Tendsto (doubleAbel 1 N t d) (𝓝[>] 0) (𝓝 (shiftedPartition N (-d/(2*π)) (t/2))):=by
  have canonical:=canonical_two_flavor_limit (by decide:0<1) N t d
  rw [physical_unit_level_prefactor] at canonical
  rw [absolutely_normalized_alt,show -2*π*(-d/(2*π))=d by field_simp [pi_pos.ne'] <;>ring,
    show 2*(t/2)=t by ring]
  exact canonical

/-- mA,mB independently displace the two determinants by −πmA and
−πmB in the same angular conventions as the one-mass canonical model. -/
def canonicalTwoMass (N:ℕ)(mA mB:ℝ):ℂ:=shiftedPartition N (mB/2) (-π*mA/2)
theorem original_two_mass_Abel_limit (N:ℕ)(mA mB:ℝ):Tendsto (doubleAbel 1 N (-π*mA) (-π*mB)) (𝓝[>] 0)
    (𝓝 (canonicalTwoMass N mA mB)):=by
  have h:=actual_original_double_localization N (-π*mA) (-π*mB)
  rwa [show -(-π*mB)/(2*π)=mB/2 by field_simp [pi_pos.ne'] <;>ring] at h

theorem undeformed_axes_agree (N:ℕ)(m:ℝ):
    canonicalTwoMass N m 0=partition 1 N m ∧ canonicalTwoMass N 0 m=partition 1 N m:=by
  constructor
  · simp only [canonicalTwoMass,zero_div,original_mass_calibration]
  · simp only [canonicalTwoMass,mul_zero,zero_div,recover_FI_partition];congr 1;ring

theorem exchanged_true_masses (N:ℕ)(mA mB:ℝ):
    canonicalTwoMass N mA mB=canonicalTwoMass N mB mA:=by
  unfold canonicalTwoMass
  rw [actual_two_source_mirror,show -(-π*mA/2)/π=mA/2 by field_simp [pi_pos.ne'] <;>ring,
    show -π*(mB/2)= -π*mB/2 by ring]

theorem two_mass_reflection_chambers (N:ℕ)(a b:ℝ):
    canonicalTwoMass N (-a) b=canonicalTwoMass N a b ∧ canonicalTwoMass N a (-b)=canonicalTwoMass N a b ∧
      ((canonicalTwoMass N a b).re:ℂ)=canonicalTwoMass N a b:=by
  unfold canonicalTwoMass
  constructor
  · rw [show -π*(-a)/2= -(-π*a/2) by ring,determinant_even_b]
  constructor
  · rw [neg_div,determinant_even_FI]
  · exact real_biflavored_partition _ _ _

#print axioms actual_original_double_localization
#print axioms exchanged_true_masses
end AdS4CFT3.M2AllRankOrdered
