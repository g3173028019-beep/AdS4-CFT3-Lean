import AdS4CFT3.MellinOddKKTwist29NormalizedP5Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Actual new τ29 p5,q=10,l=2 disjoint original normalized
radial shell 1, spin offsets 4 through 4. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band1NormSpin4
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 5 10 2 1 4 1=685720318358869007196275125/13322235464565953161373939662848 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band1NormSpin4
