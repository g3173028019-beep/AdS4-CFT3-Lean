import AdS4CFT3.MellinOddKKTwist29NormalizedP5Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Actual new τ29 p5,q=9,l=3 disjoint original normalized
radial shell 1, spin offsets 4 through 4. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth9Band1NormSpin4
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 5 9 3 1 4 1=13053872565628840929725/27297093757001785348718592 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth9Band1NormSpin4
