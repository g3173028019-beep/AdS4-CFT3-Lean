import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band4NormShell5Spin0
import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band4NormShell5Spin2
import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band4NormShell5Spin4
import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band4NormShell5Spin5
/-! Exact original normalized single radial-shell glue. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band4NormShell5
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
theorem measured : strip grid 5 10 2 5 0 6=657797807058723441751115820010706201/55475527546490591852757705200008358264832 := by
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 5 10 2 5 0 2 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 10 2 5 2 2 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 10 2 5 4 1 1]
  rw [MellinOddKKTwist29Charge5Depth10Band4NormShell5Spin0.measured,
    MellinOddKKTwist29Charge5Depth10Band4NormShell5Spin2.measured,
    MellinOddKKTwist29Charge5Depth10Band4NormShell5Spin4.measured,
    MellinOddKKTwist29Charge5Depth10Band4NormShell5Spin5.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band4NormShell5
