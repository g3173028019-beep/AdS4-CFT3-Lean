import AdS4CFT3.MellinOddKKSixthRadialJoinContract
import AdS4CFT3.MellinOddKKSixthRadialResume54
import AdS4CFT3.MellinOddKKSixthRadialGainLimit
import AdS4CFT3.MellinOddKKSixthFirstRadialNodes54
import AdS4CFT3.MellinOddKKSixthFirstRadialNodes60
import AdS4CFT3.MellinOddKKSixthFirstRadialNodes66
import AdS4CFT3.MellinOddKKSixthFirstRadialNodes72
import AdS4CFT3.MellinOddKKSixthFirstRadialNodes78
/-! # First radial spin ten: the completed sixth-diagonal charge ray
Only proof terms from checkpoint45 are composed. The 80 equations and
the pole/degree bound are not independently reevaluated. The spin-12
ancestor is included before the radial primary is read from a real
22pp block expansion. -/
namespace AdS4CFT3.MellinOddKKSixthFirstRadialRay
open Filter
open scoped Topology
open MellinOddKKSixthTriangle (table spin10)
open MellinOddKKCertifiedRowPrefix (interval concatenate to_replays)
open MellinOddKKHigherRowCertificate (Replays)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKTriangularReplay (cell)
open MellinOddKKPhysicalBlockRecovery (Expansion recovery)

theorem suffix : interval table 1 5 54 26 :=
  MellinOddKKSixthRadialJoinContract.suffix
    MellinOddKKSixthFirstRadialNodes54.verified MellinOddKKSixthFirstRadialNodes60.verified
    MellinOddKKSixthFirstRadialNodes66.verified MellinOddKKSixthFirstRadialNodes72.verified
    MellinOddKKSixthFirstRadialNodes78.verified
theorem samples : Replays table 1 5 80 :=
  MellinOddKKSixthRadialJoinContract.restored MellinOddKKSixthRadialResume54.measured suffix
theorem edge {p : ℚ} (hp : 1 < p) : cell p (table p) 1 5 = table p 1 5 :=
  MellinOddKKSixthRadialFrontier.edge_from samples hp
theorem all_prefix {p : ℚ} (hp : 1 < p) {q l : ℕ} (inside : q+l ≤ 6) (radial : q ≤ 1) :
    spectrum p q l = table p q l :=
  MellinOddKKSixthRadialFrontier.spectrum_from samples hp inside radial
theorem actual {p : ℚ} (hp : 1 < p) : spectrum p 1 5 = spin10 p :=
  MellinOddKKSixthRadialResume54.remaining suffix hp
theorem expanded {p : ℚ} (hp : 1 < p) {g : ℕ → ℕ → ℝ} (H : Expansion p g) :
    g 1 5 = (spin10 p : ℝ) := by rw [recovery hp H,actual hp]
theorem physical_ratio {p : ℚ} (hp : 1 < p) :
    spectrum p 1 5 / spectrum p 0 6 = MellinOddKKSixthRadialAmplification.gain p :=
  MellinOddKKSixthRadialGainLimit.primary_ratio samples hp
theorem measured_intercept :
    Tendsto (fun p : ℚ => spectrum p 1 5 / spectrum p 0 6 - 161*p/176) atTop (𝓝 (637/352)) :=
  MellinOddKKSixthRadialGainLimit.primary_asymptotic samples
#print axioms actual
#print axioms measured_intercept
end AdS4CFT3.MellinOddKKSixthFirstRadialRay
