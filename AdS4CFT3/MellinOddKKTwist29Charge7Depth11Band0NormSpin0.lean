import AdS4CFT3.MellinOddKKTwist29NormalizedP7Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Actual new τ29 p7,q=11,l=0 disjoint original normalized
radial shell 0, spin offsets 0 through 1. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge7Depth11Band0NormSpin0
open MellinOddKKTwist29NormalizedP7Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 7 11 0 0 0 2=279607570844516176575/222948847096348877428621312 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge7Depth11Band0NormSpin0
