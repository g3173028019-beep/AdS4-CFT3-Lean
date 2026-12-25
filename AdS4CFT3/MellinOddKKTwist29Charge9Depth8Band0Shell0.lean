import AdS4CFT3.MellinOddKKTwist29Charge9Depth8Band0Shell0Spin0
import AdS4CFT3.MellinOddKKTwist29Charge9Depth8Band0Shell0Spin2
import AdS4CFT3.MellinOddKKTwist29Charge9Depth8Band0Shell0Spin4
import AdS4CFT3.MellinOddKKTwist29Charge9Depth8Band0Shell0Spin5
import AdS4CFT3.MellinOddKKTwist29Charge9Depth8Band0Shell0Spin6
import AdS4CFT3.MellinOddKKTwist29Charge9Depth8Band0Shell0Spin7
import AdS4CFT3.MellinOddKKTwist29Charge9Depth8Band0Shell0Spin8
/-! Exact sum of independently checked original absolute spin strips. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge9Depth8Band0Shell0
open MellinOddKKTwist29SourceGrid (next9)
open MellinOddKKClosedTrialRows (strip)
theorem measured : strip next9 9 8 2 0 0 9=39744342791158847611693342576729885483/48675171526880931432452434930921971182993408 := by
  rw [MellinOddKKClosedTrialRows.append next9 9 8 2 0 0 2 7,
    MellinOddKKClosedTrialRows.append next9 9 8 2 0 2 2 5,
    MellinOddKKClosedTrialRows.append next9 9 8 2 0 4 1 4,
    MellinOddKKClosedTrialRows.append next9 9 8 2 0 5 1 3,
    MellinOddKKClosedTrialRows.append next9 9 8 2 0 6 1 2,
    MellinOddKKClosedTrialRows.append next9 9 8 2 0 7 1 1]
  rw [MellinOddKKTwist29Charge9Depth8Band0Shell0Spin0.measured,
    MellinOddKKTwist29Charge9Depth8Band0Shell0Spin2.measured,
    MellinOddKKTwist29Charge9Depth8Band0Shell0Spin4.measured,
    MellinOddKKTwist29Charge9Depth8Band0Shell0Spin5.measured,
    MellinOddKKTwist29Charge9Depth8Band0Shell0Spin6.measured,
    MellinOddKKTwist29Charge9Depth8Band0Shell0Spin7.measured,
    MellinOddKKTwist29Charge9Depth8Band0Shell0Spin8.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge9Depth8Band0Shell0
