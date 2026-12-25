import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band2NormShell2Spin0
import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band2NormShell2Spin2
import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band2NormShell2Spin4
import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band2NormShell2Spin5
import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band2NormShell2Spin6
import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band2NormShell2Spin7
import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band2NormShell2Spin8
/-! Exact original normalized single radial-shell glue. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band2NormShell2
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
theorem measured : strip grid 5 10 2 2 0 9=18943433712229184199265666151697158437/906362242832766078367929398113756438855680 := by
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 5 10 2 2 0 2 7,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 10 2 2 2 2 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 10 2 2 4 1 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 10 2 2 5 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 10 2 2 6 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 10 2 2 7 1 1]
  rw [MellinOddKKTwist29Charge5Depth10Band2NormShell2Spin0.measured,
    MellinOddKKTwist29Charge5Depth10Band2NormShell2Spin2.measured,
    MellinOddKKTwist29Charge5Depth10Band2NormShell2Spin4.measured,
    MellinOddKKTwist29Charge5Depth10Band2NormShell2Spin5.measured,
    MellinOddKKTwist29Charge5Depth10Band2NormShell2Spin6.measured,
    MellinOddKKTwist29Charge5Depth10Band2NormShell2Spin7.measured,
    MellinOddKKTwist29Charge5Depth10Band2NormShell2Spin8.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band2NormShell2
