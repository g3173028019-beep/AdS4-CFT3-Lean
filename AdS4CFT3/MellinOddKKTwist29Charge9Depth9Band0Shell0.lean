import AdS4CFT3.MellinOddKKTwist29Charge9Depth9Band0Shell0Spin0
import AdS4CFT3.MellinOddKKTwist29Charge9Depth9Band0Shell0Spin2
import AdS4CFT3.MellinOddKKTwist29Charge9Depth9Band0Shell0Spin4
import AdS4CFT3.MellinOddKKTwist29Charge9Depth9Band0Shell0Spin5
import AdS4CFT3.MellinOddKKTwist29Charge9Depth9Band0Shell0Spin6
import AdS4CFT3.MellinOddKKTwist29Charge9Depth9Band0Shell0Spin7
import AdS4CFT3.MellinOddKKTwist29Charge9Depth9Band0Shell0Spin8
import AdS4CFT3.MellinOddKKTwist29Charge9Depth9Band0Shell0Spin9
/-! Exact sum of independently checked original absolute spin strips. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge9Depth9Band0Shell0
open MellinOddKKTwist29SourceGrid (next9)
open MellinOddKKClosedTrialRows (strip)
theorem measured : strip next9 9 9 1 0 0 10=533307211740581287001763995325013133545/140299023812774449422951135977363328703922176 := by
  rw [MellinOddKKClosedTrialRows.append next9 9 9 1 0 0 2 8,
    MellinOddKKClosedTrialRows.append next9 9 9 1 0 2 2 6,
    MellinOddKKClosedTrialRows.append next9 9 9 1 0 4 1 5,
    MellinOddKKClosedTrialRows.append next9 9 9 1 0 5 1 4,
    MellinOddKKClosedTrialRows.append next9 9 9 1 0 6 1 3,
    MellinOddKKClosedTrialRows.append next9 9 9 1 0 7 1 2,
    MellinOddKKClosedTrialRows.append next9 9 9 1 0 8 1 1]
  rw [MellinOddKKTwist29Charge9Depth9Band0Shell0Spin0.measured,
    MellinOddKKTwist29Charge9Depth9Band0Shell0Spin2.measured,
    MellinOddKKTwist29Charge9Depth9Band0Shell0Spin4.measured,
    MellinOddKKTwist29Charge9Depth9Band0Shell0Spin5.measured,
    MellinOddKKTwist29Charge9Depth9Band0Shell0Spin6.measured,
    MellinOddKKTwist29Charge9Depth9Band0Shell0Spin7.measured,
    MellinOddKKTwist29Charge9Depth9Band0Shell0Spin8.measured,
    MellinOddKKTwist29Charge9Depth9Band0Shell0Spin9.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge9Depth9Band0Shell0
