import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band2NormShell3Spin0
import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band2NormShell3Spin2
import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band2NormShell3Spin4
import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band2NormShell3Spin5
import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band2NormShell3Spin6
import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band2NormShell3Spin7
/-! Exact original normalized single radial-shell glue. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band2NormShell3
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
theorem measured : strip grid 5 10 2 3 0 8=8260784909864998687454782189468411936321/337291207482662798464766847616050818250178560 := by
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 5 10 2 3 0 2 6,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 10 2 3 2 2 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 10 2 3 4 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 10 2 3 5 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 10 2 3 6 1 1]
  rw [MellinOddKKTwist29Charge5Depth10Band2NormShell3Spin0.measured,
    MellinOddKKTwist29Charge5Depth10Band2NormShell3Spin2.measured,
    MellinOddKKTwist29Charge5Depth10Band2NormShell3Spin4.measured,
    MellinOddKKTwist29Charge5Depth10Band2NormShell3Spin5.measured,
    MellinOddKKTwist29Charge5Depth10Band2NormShell3Spin6.measured,
    MellinOddKKTwist29Charge5Depth10Band2NormShell3Spin7.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band2NormShell3
