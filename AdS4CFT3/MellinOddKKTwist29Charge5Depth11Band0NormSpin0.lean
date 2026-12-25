import AdS4CFT3.MellinOddKKTwist29NormalizedP5Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Actual new τ29 p5,q=11,l=1 disjoint original normalized
radial shell 0, spin offsets 0 through 1. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth11Band0NormSpin0
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 5 11 1 0 0 2=-1070568382753849957275/471693428567481922493612032 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth11Band0NormSpin0
