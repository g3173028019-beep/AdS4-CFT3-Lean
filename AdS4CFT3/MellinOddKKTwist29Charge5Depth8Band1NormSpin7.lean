import AdS4CFT3.MellinOddKKTwist29NormalizedP5Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Actual new τ29 p5,q=8,l=4 disjoint original normalized
radial shell 1, spin offsets 7 through 7. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth8Band1NormSpin7
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 5 8 4 1 7 1=-302725498845/40107985158012928 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth8Band1NormSpin7
