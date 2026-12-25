import AdS4CFT3.MellinOddKKTwist27Charge5Depth7Band0Shell0Spin0
import AdS4CFT3.MellinOddKKTwist27Charge5Depth7Band0Shell0Spin2
import AdS4CFT3.MellinOddKKTwist27Charge5Depth7Band0Shell0Spin4
import AdS4CFT3.MellinOddKKTwist27Charge5Depth7Band0Shell0Spin6
/-! Join exactly the bounded actual spin portions in this radial shell. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge5Depth7Band0Shell0
open MellinOddKKTwist27SourceGrid (next5)
open MellinOddKKClosedTrialRows (strip)
theorem measured:strip next5 5 7 4 0 0 8=7225310953235474232889321/3743407830485547948156155533983744:=by
  rw [MellinOddKKClosedTrialRows.append next5 5 7 4 0 0 2 6,
    MellinOddKKClosedTrialRows.append next5 5 7 4 0 2 2 4,
    MellinOddKKClosedTrialRows.append next5 5 7 4 0 4 2 2]
  rw [MellinOddKKTwist27Charge5Depth7Band0Shell0Spin0.measured,
    MellinOddKKTwist27Charge5Depth7Band0Shell0Spin2.measured,
    MellinOddKKTwist27Charge5Depth7Band0Shell0Spin4.measured,
    MellinOddKKTwist27Charge5Depth7Band0Shell0Spin6.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge5Depth7Band0Shell0
