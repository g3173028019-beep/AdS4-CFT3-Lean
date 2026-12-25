import AdS4CFT3.MellinOddKKTwist27Charge5Depth6Band0Shell0Spin0
import AdS4CFT3.MellinOddKKTwist27Charge5Depth6Band0Shell0Spin2
import AdS4CFT3.MellinOddKKTwist27Charge5Depth6Band0Shell0Spin4
import AdS4CFT3.MellinOddKKTwist27Charge5Depth6Band0Shell0Spin6
/-! Join exactly the bounded actual spin portions in this radial shell. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge5Depth6Band0Shell0
open MellinOddKKTwist27SourceGrid (next5)
open MellinOddKKClosedTrialRows (strip)
theorem measured:strip next5 5 6 5 0 0 7=595221148379450184178204747/1313072285154930664891697633458913280:=by
  rw [MellinOddKKClosedTrialRows.append next5 5 6 5 0 0 2 5,
    MellinOddKKClosedTrialRows.append next5 5 6 5 0 2 2 3,
    MellinOddKKClosedTrialRows.append next5 5 6 5 0 4 2 1]
  rw [MellinOddKKTwist27Charge5Depth6Band0Shell0Spin0.measured,
    MellinOddKKTwist27Charge5Depth6Band0Shell0Spin2.measured,
    MellinOddKKTwist27Charge5Depth6Band0Shell0Spin4.measured,
    MellinOddKKTwist27Charge5Depth6Band0Shell0Spin6.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge5Depth6Band0Shell0
