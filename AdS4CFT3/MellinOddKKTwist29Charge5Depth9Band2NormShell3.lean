import AdS4CFT3.MellinOddKKTwist29Charge5Depth9Band2NormShell3Spin0
import AdS4CFT3.MellinOddKKTwist29Charge5Depth9Band2NormShell3Spin2
import AdS4CFT3.MellinOddKKTwist29Charge5Depth9Band2NormShell3Spin4
import AdS4CFT3.MellinOddKKTwist29Charge5Depth9Band2NormShell3Spin5
import AdS4CFT3.MellinOddKKTwist29Charge5Depth9Band2NormShell3Spin6
/-! Exact original normalized single radial-shell glue. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth9Band2NormShell3
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
theorem measured : strip grid 5 9 3 3 0 7=965239883230589172105057235372463/11073918278462002606383939178368860160 := by
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 5 9 3 3 0 2 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 9 3 3 2 2 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 9 3 3 4 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 9 3 3 5 1 1]
  rw [MellinOddKKTwist29Charge5Depth9Band2NormShell3Spin0.measured,
    MellinOddKKTwist29Charge5Depth9Band2NormShell3Spin2.measured,
    MellinOddKKTwist29Charge5Depth9Band2NormShell3Spin4.measured,
    MellinOddKKTwist29Charge5Depth9Band2NormShell3Spin5.measured,
    MellinOddKKTwist29Charge5Depth9Band2NormShell3Spin6.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth9Band2NormShell3
