import AdS4CFT3.MellinOddKKTwist29NormalizedP5Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Actual new τ29 p5,q=11,l=1 disjoint original normalized
radial shell 0, spin offsets 5 through 5. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth11Band0NormSpin5
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 5 11 1 0 5 1=-2330248813531173818290125/3709741135843162864949785526272 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth11Band0NormSpin5
