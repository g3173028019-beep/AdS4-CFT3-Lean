import AdS4CFT3.MellinEinsteinAnomalous
import AdS4CFT3.MellinKOneSpinProductDictionary
/-!
# Spherical Einstein anomalous dimensions with the tree correction retained

At order c_T⁻² there is no R⁴ vertex or k^(−2/3) conversion. The
common even-twist cut and the complete corrected tree contribution
(including the derivative of the supersymmetric conformal block)
come from the earlier k=2 calculation. The additional odd-twist cube
comes from the independent k=1 source. Both conventions in the
ancillary normalization remain available explicitly.
-/
namespace AdS4CFT3.MellinKOneEinsteinAnomalous
open Real
open MellinKOneEinsteinOddSource (common)
open MellinKOneSpinProductDictionary (treeOdd)
noncomputable section

def twistTwo (j:ℕ) (factor:ℝ):ℝ:=MellinEinsteinAnomalous.shift j+
  MellinKOneEinsteinOddMeasurement.shift j factor

theorem all_allowed (j:ℕ) (physical:2≤j) (factor:ℝ):twistTwo j factor=
    (MellinEinsteinAnomalous.A j:ℝ)/π^4+
    ((MellinEinsteinAnomalous.B j:ℝ)+factor*(treeOdd j:ℝ))/π^2:=by
  rw [twistTwo,MellinEinsteinAnomalous.all_spins j physical,
    MellinKOneSpinProductDictionary.charge_correction j physical]
  ring

/-- Main-text order-c_T⁻² shifts at the two first physical spins.
Unlike a difference of tables, both summands on the LHS are defined
by their own physical inversions. -/
theorem reported:
    twistTwo 2 1=1645242368/(1125*π^4)-1775517856/(3315*π^2) ∧
    twistTwo 4 1=80952501344/(25725*π^4)-2328151696/(6783*π^2):=by
  rw [all_allowed 2 (by decide),all_allowed 4 (by decide),
    MellinEinsteinAnomalous.examples.1,MellinEinsteinAnomalous.examples.2.1,
    MellinEinsteinAnomalous.examples.2.2.1,MellinEinsteinAnomalous.examples.2.2.2.1,
    MellinKOneSpinProductDictionary.actual_coefficients.1,
    MellinKOneSpinProductDictionary.actual_coefficients.2.1]
  push_cast
  constructor <;> field_simp [pi_ne_zero] <;> ring

/-- The same actual sources at spin 6 and 8, in the main-text units.
No extrapolation or tail fit is made. -/
theorem higher:
    twistTwo 6 1=390813996864224/(99324225*π^4)-46445023536/(115115*π^2) ∧
    twistTwo 8 1=76216910580802304/(16082705925*π^4)-68666178557984/(142760475*π^2):=by
  rw [all_allowed 6 (by decide),all_allowed 8 (by decide),
    MellinEinsteinAnomalous.examples.2.2.2.2.1,MellinEinsteinAnomalous.examples.2.2.2.2.2.1,
    MellinEinsteinAnomalous.examples.2.2.2.2.2.2.1,MellinEinsteinAnomalous.examples.2.2.2.2.2.2.2.1,
    MellinKOneSpinProductDictionary.actual_coefficients.2.2.1,
    MellinKOneSpinProductDictionary.actual_coefficients.2.2.2.1]
  push_cast
  constructor <;> field_simp [pi_ne_zero] <;> ring

/-- The known normalization derivative equals zero at ℓ=2 but is
not dropped at the other spins: its value is identical across the
orbifold because the Einstein tree stress-tensor block is the same. -/
theorem normalizer_not_rescaled (j:ℕ):
    MellinEinsteinAnomalous.ordinary j+MellinEinsteinAnomalous.superBlock j=
      (MellinEinsteinNormalization.alt j:ℝ)-7/12:=by
  rw [(MellinEinsteinAnomalous.block_corrections j).1,(MellinEinsteinAnomalous.block_corrections j).2]
  ring
#print axioms reported
end
end AdS4CFT3.MellinKOneEinsteinAnomalous
