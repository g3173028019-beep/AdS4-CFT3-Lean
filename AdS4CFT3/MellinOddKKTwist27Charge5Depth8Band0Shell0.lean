import AdS4CFT3.MellinOddKKTwist27Charge5Depth8Band0Shell0Spin0
import AdS4CFT3.MellinOddKKTwist27Charge5Depth8Band0Shell0Spin2
import AdS4CFT3.MellinOddKKTwist27Charge5Depth8Band0Shell0Spin4
import AdS4CFT3.MellinOddKKTwist27Charge5Depth8Band0Shell0Spin6
import AdS4CFT3.MellinOddKKTwist27Charge5Depth8Band0Shell0Spin8
/-! Join exactly the bounded actual spin portions in this radial shell. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge5Depth8Band0Shell0
open MellinOddKKTwist27SourceGrid (next5)
open MellinOddKKClosedTrialRows (strip)
theorem measured:strip next5 5 8 3 0 0 9=96512136999017074542703735781/11773017626877048296951109154378874880:=by
  rw [MellinOddKKClosedTrialRows.append next5 5 8 3 0 0 2 7,
    MellinOddKKClosedTrialRows.append next5 5 8 3 0 2 2 5,
    MellinOddKKClosedTrialRows.append next5 5 8 3 0 4 2 3,
    MellinOddKKClosedTrialRows.append next5 5 8 3 0 6 2 1]
  rw [MellinOddKKTwist27Charge5Depth8Band0Shell0Spin0.measured,
    MellinOddKKTwist27Charge5Depth8Band0Shell0Spin2.measured,
    MellinOddKKTwist27Charge5Depth8Band0Shell0Spin4.measured,
    MellinOddKKTwist27Charge5Depth8Band0Shell0Spin6.measured,
    MellinOddKKTwist27Charge5Depth8Band0Shell0Spin8.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge5Depth8Band0Shell0
