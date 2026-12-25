import AdS4CFT3.MellinOddKKTwist29Charge5Depth7Band0Shell0Spin0
import AdS4CFT3.MellinOddKKTwist29Charge5Depth7Band0Shell0Spin2
import AdS4CFT3.MellinOddKKTwist29Charge5Depth7Band0Shell0Spin4
import AdS4CFT3.MellinOddKKTwist29Charge5Depth7Band0Shell0Spin5
import AdS4CFT3.MellinOddKKTwist29Charge5Depth7Band0Shell0Spin6
import AdS4CFT3.MellinOddKKTwist29Charge5Depth7Band0Shell0Spin7
/-! Exact sum of independently checked original absolute spin strips. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth7Band0Shell0
open MellinOddKKTwist29SourceGrid (next5)
open MellinOddKKClosedTrialRows (strip)
theorem measured : strip next5 5 7 5 0 0 8=11644348898349318366127710130079/102414240767715694845746161407165342941184 := by
  rw [MellinOddKKClosedTrialRows.append next5 5 7 5 0 0 2 6,
    MellinOddKKClosedTrialRows.append next5 5 7 5 0 2 2 4,
    MellinOddKKClosedTrialRows.append next5 5 7 5 0 4 1 3,
    MellinOddKKClosedTrialRows.append next5 5 7 5 0 5 1 2,
    MellinOddKKClosedTrialRows.append next5 5 7 5 0 6 1 1]
  simp only [MellinOddKKTwist29Charge5Depth7Band0Shell0Spin0.measured,
    MellinOddKKTwist29Charge5Depth7Band0Shell0Spin2.measured,
    MellinOddKKTwist29Charge5Depth7Band0Shell0Spin4.measured,
    MellinOddKKTwist29Charge5Depth7Band0Shell0Spin5.measured,
    MellinOddKKTwist29Charge5Depth7Band0Shell0Spin6.measured,
    MellinOddKKTwist29Charge5Depth7Band0Shell0Spin7.measured] <;> decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth7Band0Shell0
