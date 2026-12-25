import AdS4CFT3.MellinOddKKTwist27Charge5Depth10Band0Shell0Spin0
import AdS4CFT3.MellinOddKKTwist27Charge5Depth10Band0Shell0Spin2
import AdS4CFT3.MellinOddKKTwist27Charge5Depth10Band0Shell0Spin4
import AdS4CFT3.MellinOddKKTwist27Charge5Depth10Band0Shell0Spin6
import AdS4CFT3.MellinOddKKTwist27Charge5Depth10Band0Shell0Spin8
import AdS4CFT3.MellinOddKKTwist27Charge5Depth10Band0Shell0Spin10
/-! Join exactly the bounded actual spin portions in this radial shell. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge5Depth10Band0Shell0
open MellinOddKKTwist27SourceGrid (next5)
open MellinOddKKClosedTrialRows (strip)
theorem measured:strip next5 5 10 1 0 0 11=522833315628236516255878581118415951/3417208736374909577532663841145300327596032:=by
  rw [MellinOddKKClosedTrialRows.append next5 5 10 1 0 0 2 9,
    MellinOddKKClosedTrialRows.append next5 5 10 1 0 2 2 7,
    MellinOddKKClosedTrialRows.append next5 5 10 1 0 4 2 5,
    MellinOddKKClosedTrialRows.append next5 5 10 1 0 6 2 3,
    MellinOddKKClosedTrialRows.append next5 5 10 1 0 8 2 1]
  rw [MellinOddKKTwist27Charge5Depth10Band0Shell0Spin0.measured,
    MellinOddKKTwist27Charge5Depth10Band0Shell0Spin2.measured,
    MellinOddKKTwist27Charge5Depth10Band0Shell0Spin4.measured,
    MellinOddKKTwist27Charge5Depth10Band0Shell0Spin6.measured,
    MellinOddKKTwist27Charge5Depth10Band0Shell0Spin8.measured,
    MellinOddKKTwist27Charge5Depth10Band0Shell0Spin10.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge5Depth10Band0Shell0
