import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band2NormShell3Spin0
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band2NormShell3Spin2
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band2NormShell3Spin4
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band2NormShell3Spin5
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band2NormShell3Spin6
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band2NormShell3Spin7
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band2NormShell3Spin8
/-! Exact original normalized single radial-shell glue. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band2NormShell3
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
theorem measured : strip grid 3 11 2 3 0 9=141096564235833222679406228524308325/109141408137706080527600143134166043590656 := by
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 11 2 3 0 2 7,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 2 3 2 2 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 2 3 4 1 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 2 3 5 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 2 3 6 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 2 3 7 1 1]
  rw [MellinOddKKTwist29Charge3Depth11Band2NormShell3Spin0.measured,
    MellinOddKKTwist29Charge3Depth11Band2NormShell3Spin2.measured,
    MellinOddKKTwist29Charge3Depth11Band2NormShell3Spin4.measured,
    MellinOddKKTwist29Charge3Depth11Band2NormShell3Spin5.measured,
    MellinOddKKTwist29Charge3Depth11Band2NormShell3Spin6.measured,
    MellinOddKKTwist29Charge3Depth11Band2NormShell3Spin7.measured,
    MellinOddKKTwist29Charge3Depth11Band2NormShell3Spin8.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band2NormShell3
