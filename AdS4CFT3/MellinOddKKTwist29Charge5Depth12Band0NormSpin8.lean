import AdS4CFT3.MellinOddKKTwist29NormalizedP5Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Actual new τ29 p5,q=12,l=0 disjoint original normalized
radial shell 0, spin offsets 8 through 8. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band0NormSpin8
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 5 12 0 0 8 1=2001775103781600105075/29815469396868591963867403255808 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band0NormSpin8
