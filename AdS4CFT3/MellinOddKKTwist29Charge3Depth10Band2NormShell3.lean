import AdS4CFT3.MellinOddKKTwist29Charge3Depth10Band2NormShell3Spin0
import AdS4CFT3.MellinOddKKTwist29Charge3Depth10Band2NormShell3Spin2
import AdS4CFT3.MellinOddKKTwist29Charge3Depth10Band2NormShell3Spin4
import AdS4CFT3.MellinOddKKTwist29Charge3Depth10Band2NormShell3Spin5
import AdS4CFT3.MellinOddKKTwist29Charge3Depth10Band2NormShell3Spin6
import AdS4CFT3.MellinOddKKTwist29Charge3Depth10Band2NormShell3Spin7
/-! Exact original normalized single radial-shell glue. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth10Band2NormShell3
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
theorem measured : strip grid 3 10 3 3 0 8=101863799223614810600330072412913/20177462771575500051679470328800608256 := by
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 10 3 3 0 2 6,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 10 3 3 2 2 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 10 3 3 4 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 10 3 3 5 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 10 3 3 6 1 1]
  rw [MellinOddKKTwist29Charge3Depth10Band2NormShell3Spin0.measured,
    MellinOddKKTwist29Charge3Depth10Band2NormShell3Spin2.measured,
    MellinOddKKTwist29Charge3Depth10Band2NormShell3Spin4.measured,
    MellinOddKKTwist29Charge3Depth10Band2NormShell3Spin5.measured,
    MellinOddKKTwist29Charge3Depth10Band2NormShell3Spin6.measured,
    MellinOddKKTwist29Charge3Depth10Band2NormShell3Spin7.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth10Band2NormShell3
