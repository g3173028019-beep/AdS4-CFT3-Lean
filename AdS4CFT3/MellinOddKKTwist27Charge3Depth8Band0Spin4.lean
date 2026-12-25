import AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band0Spin4Offset4
import AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band0Spin4Offset5
/-! Exact sum of independently measured original normalized ancestors. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band0Spin4
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
theorem measured : strip grid 3 8 4 0 4 2=175636557600368795703125/130735724437500232206385152 := by
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 8 4 0 4 1 1]
  rw [MellinOddKKTwist27Charge3Depth8Band0Spin4Offset4.measured,
    MellinOddKKTwist27Charge3Depth8Band0Spin4Offset5.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band0Spin4
