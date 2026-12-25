import AdS4CFT3.MellinOddKKTwist29NormalizedP5Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Actual new τ29 p5,q=10,l=2 disjoint original normalized
radial shell 0, spin offsets 0 through 1. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band0NormSpin0
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 5 10 2 0 0 2=-5687831783440375638825/139808367937970168035016704 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band0NormSpin0
