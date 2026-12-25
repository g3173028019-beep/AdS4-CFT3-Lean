import AdS4CFT3.MellinOddKKTwist29NormalizedP5Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Actual new τ29 p5,q=12,l=0 disjoint original normalized
radial shell 0, spin offsets 7 through 7. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band0NormSpin7
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 5 12 0 0 7 1=-118462136159673306248005/317791067835299473535825835196416 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band0NormSpin7
