import AdS4CFT3.MellinOddKKTwist27Charge5Depth11Band0Shell0Spin0
import AdS4CFT3.MellinOddKKTwist27Charge5Depth11Band0Shell0Spin2
import AdS4CFT3.MellinOddKKTwist27Charge5Depth11Band0Shell0Spin4
import AdS4CFT3.MellinOddKKTwist27Charge5Depth11Band0Shell0Spin6
import AdS4CFT3.MellinOddKKTwist27Charge5Depth11Band0Shell0Spin8
import AdS4CFT3.MellinOddKKTwist27Charge5Depth11Band0Shell0Spin10
/-! Join exactly the bounded actual spin portions in this radial shell. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge5Depth11Band0Shell0
open MellinOddKKTwist27SourceGrid (next5)
open MellinOddKKClosedTrialRows (strip)
theorem measured:strip next5 5 11 0 0 0 12=711524487802435899844848235054901650447/993126289008958095970430428832852907707596800:=by
  rw [MellinOddKKClosedTrialRows.append next5 5 11 0 0 0 2 10,
    MellinOddKKClosedTrialRows.append next5 5 11 0 0 2 2 8,
    MellinOddKKClosedTrialRows.append next5 5 11 0 0 4 2 6,
    MellinOddKKClosedTrialRows.append next5 5 11 0 0 6 2 4,
    MellinOddKKClosedTrialRows.append next5 5 11 0 0 8 2 2]
  rw [MellinOddKKTwist27Charge5Depth11Band0Shell0Spin0.measured,
    MellinOddKKTwist27Charge5Depth11Band0Shell0Spin2.measured,
    MellinOddKKTwist27Charge5Depth11Band0Shell0Spin4.measured,
    MellinOddKKTwist27Charge5Depth11Band0Shell0Spin6.measured,
    MellinOddKKTwist27Charge5Depth11Band0Shell0Spin8.measured,
    MellinOddKKTwist27Charge5Depth11Band0Shell0Spin10.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge5Depth11Band0Shell0
