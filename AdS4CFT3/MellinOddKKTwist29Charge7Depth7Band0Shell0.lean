import AdS4CFT3.MellinOddKKTwist29Charge7Depth7Band0Shell0Spin0
import AdS4CFT3.MellinOddKKTwist29Charge7Depth7Band0Shell0Spin2
import AdS4CFT3.MellinOddKKTwist29Charge7Depth7Band0Shell0Spin4
import AdS4CFT3.MellinOddKKTwist29Charge7Depth7Band0Shell0Spin5
import AdS4CFT3.MellinOddKKTwist29Charge7Depth7Band0Shell0Spin6
import AdS4CFT3.MellinOddKKTwist29Charge7Depth7Band0Shell0Spin7
/-! Exact sum of independently checked original absolute spin strips. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge7Depth7Band0Shell0
open MellinOddKKTwist29SourceGrid (next7)
open MellinOddKKClosedTrialRows (strip)
theorem measured : strip next7 7 7 4 0 0 8=352422388650719557443636342215/74950296828074763900947965270432940032 := by
  rw [MellinOddKKClosedTrialRows.append next7 7 7 4 0 0 2 6,
    MellinOddKKClosedTrialRows.append next7 7 7 4 0 2 2 4,
    MellinOddKKClosedTrialRows.append next7 7 7 4 0 4 1 3,
    MellinOddKKClosedTrialRows.append next7 7 7 4 0 5 1 2,
    MellinOddKKClosedTrialRows.append next7 7 7 4 0 6 1 1]
  rw [MellinOddKKTwist29Charge7Depth7Band0Shell0Spin0.measured,
    MellinOddKKTwist29Charge7Depth7Band0Shell0Spin2.measured,
    MellinOddKKTwist29Charge7Depth7Band0Shell0Spin4.measured,
    MellinOddKKTwist29Charge7Depth7Band0Shell0Spin5.measured,
    MellinOddKKTwist29Charge7Depth7Band0Shell0Spin6.measured,
    MellinOddKKTwist29Charge7Depth7Band0Shell0Spin7.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge7Depth7Band0Shell0
