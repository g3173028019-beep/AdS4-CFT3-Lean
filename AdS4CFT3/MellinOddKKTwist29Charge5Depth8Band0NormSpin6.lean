import AdS4CFT3.MellinOddKKTwist29NormalizedP5Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Actual new τ29 p5,q=8,l=4 disjoint original normalized
radial shell 0, spin offsets 6 through 6. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth8Band0NormSpin6
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 5 8 4 0 6 1=657378111172900725/2464750094343787773952 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth8Band0NormSpin6
