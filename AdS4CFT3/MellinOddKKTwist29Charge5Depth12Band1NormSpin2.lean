import AdS4CFT3.MellinOddKKTwist29NormalizedP5Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Actual new τ29 p5,q=12,l=0 disjoint original normalized
radial shell 1, spin offsets 2 through 3. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band1NormSpin2
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 5 12 0 1 2 2=2285571675989251731600195/11131262638485308838611959939072 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band1NormSpin2
