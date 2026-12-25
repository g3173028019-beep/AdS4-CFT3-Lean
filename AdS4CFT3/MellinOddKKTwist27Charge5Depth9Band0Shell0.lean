import AdS4CFT3.MellinOddKKTwist27Charge5Depth9Band0Shell0Spin0
import AdS4CFT3.MellinOddKKTwist27Charge5Depth9Band0Shell0Spin2
import AdS4CFT3.MellinOddKKTwist27Charge5Depth9Band0Shell0Spin4
import AdS4CFT3.MellinOddKKTwist27Charge5Depth9Band0Shell0Spin6
import AdS4CFT3.MellinOddKKTwist27Charge5Depth9Band0Shell0Spin8
/-! Join exactly the bounded actual spin portions in this radial shell. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge5Depth9Band0Shell0
open MellinOddKKTwist27SourceGrid (next5)
open MellinOddKKClosedTrialRows (strip)
theorem measured:strip next5 5 9 2 0 0 10=141564024541004108966786102423/4039760950398987160718517847090790400:=by
  rw [MellinOddKKClosedTrialRows.append next5 5 9 2 0 0 2 8,
    MellinOddKKClosedTrialRows.append next5 5 9 2 0 2 2 6,
    MellinOddKKClosedTrialRows.append next5 5 9 2 0 4 2 4,
    MellinOddKKClosedTrialRows.append next5 5 9 2 0 6 2 2]
  rw [MellinOddKKTwist27Charge5Depth9Band0Shell0Spin0.measured,
    MellinOddKKTwist27Charge5Depth9Band0Shell0Spin2.measured,
    MellinOddKKTwist27Charge5Depth9Band0Shell0Spin4.measured,
    MellinOddKKTwist27Charge5Depth9Band0Shell0Spin6.measured,
    MellinOddKKTwist27Charge5Depth9Band0Shell0Spin8.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge5Depth9Band0Shell0
