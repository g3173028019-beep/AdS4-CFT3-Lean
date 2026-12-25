import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band4NormShell4Spin0
import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band4NormShell4Spin2
import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band4NormShell4Spin4
import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band4NormShell4Spin5
import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band4NormShell4Spin6
/-! Exact original normalized single radial-shell glue. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band4NormShell4
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
theorem measured : strip grid 5 10 2 4 0 7=352015552536835110948328993084077000347/17563092460635696014733421651013297044979712 := by
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 5 10 2 4 0 2 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 10 2 4 2 2 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 10 2 4 4 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 10 2 4 5 1 1]
  rw [MellinOddKKTwist29Charge5Depth10Band4NormShell4Spin0.measured,
    MellinOddKKTwist29Charge5Depth10Band4NormShell4Spin2.measured,
    MellinOddKKTwist29Charge5Depth10Band4NormShell4Spin4.measured,
    MellinOddKKTwist29Charge5Depth10Band4NormShell4Spin5.measured,
    MellinOddKKTwist29Charge5Depth10Band4NormShell4Spin6.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band4NormShell4
