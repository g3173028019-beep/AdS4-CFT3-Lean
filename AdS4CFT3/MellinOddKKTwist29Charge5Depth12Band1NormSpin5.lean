import AdS4CFT3.MellinOddKKTwist29NormalizedP5Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Actual new τ29 p5,q=12,l=0 disjoint original normalized
radial shell 1, spin offsets 5 through 5. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band1NormSpin5
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 5 12 0 1 5 1=-1283433157764751186516687875/120655948032263250475173731790487552 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band1NormSpin5
