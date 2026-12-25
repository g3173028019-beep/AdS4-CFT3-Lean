import AdS4CFT3.MellinOddKKTwist29NormalizedP5Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Actual new τ29 p5,q=9,l=3 disjoint original normalized
radial shell 0, spin offsets 8 through 8. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth9Band0NormSpin8
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 5 9 3 0 8 1=3721358340175/3571354504504803328 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth9Band0NormSpin8
