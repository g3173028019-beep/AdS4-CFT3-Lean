import AdS4CFT3.MellinOddKKTwist29Charge3Depth10Band2NormShell2Spin0
import AdS4CFT3.MellinOddKKTwist29Charge3Depth10Band2NormShell2Spin2
import AdS4CFT3.MellinOddKKTwist29Charge3Depth10Band2NormShell2Spin4
import AdS4CFT3.MellinOddKKTwist29Charge3Depth10Band2NormShell2Spin5
import AdS4CFT3.MellinOddKKTwist29Charge3Depth10Band2NormShell2Spin6
import AdS4CFT3.MellinOddKKTwist29Charge3Depth10Band2NormShell2Spin7
import AdS4CFT3.MellinOddKKTwist29Charge3Depth10Band2NormShell2Spin8
/-! Exact original normalized single radial-shell glue. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth10Band2NormShell2
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
theorem measured : strip grid 3 10 3 2 0 9=2814309657678679239488296697851609/564968957604114001447025169206417031168 := by
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 10 3 2 0 2 7,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 10 3 2 2 2 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 10 3 2 4 1 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 10 3 2 5 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 10 3 2 6 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 10 3 2 7 1 1]
  rw [MellinOddKKTwist29Charge3Depth10Band2NormShell2Spin0.measured,
    MellinOddKKTwist29Charge3Depth10Band2NormShell2Spin2.measured,
    MellinOddKKTwist29Charge3Depth10Band2NormShell2Spin4.measured,
    MellinOddKKTwist29Charge3Depth10Band2NormShell2Spin5.measured,
    MellinOddKKTwist29Charge3Depth10Band2NormShell2Spin6.measured,
    MellinOddKKTwist29Charge3Depth10Band2NormShell2Spin7.measured,
    MellinOddKKTwist29Charge3Depth10Band2NormShell2Spin8.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth10Band2NormShell2
