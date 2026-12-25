import AdS4CFT3.MellinOddKKTwist29NormalizedP7Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Actual new τ29 p7,q=11,l=0 disjoint original normalized
radial shell 1, spin offsets 8 through 8. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge7Depth11Band1NormSpin8
open MellinOddKKTwist29NormalizedP7Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 7 11 0 1 8 1=28491726359336529861/199479213580796956118072950784 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge7Depth11Band1NormSpin8
