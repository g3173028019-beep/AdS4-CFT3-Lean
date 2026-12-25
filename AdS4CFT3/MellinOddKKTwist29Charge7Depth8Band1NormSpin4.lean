import AdS4CFT3.MellinOddKKTwist29NormalizedP7Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Actual new τ29 p7,q=8,l=3 disjoint original normalized
radial shell 1, spin offsets 4 through 4. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge7Depth8Band1NormSpin4
open MellinOddKKTwist29NormalizedP7Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 7 8 3 1 4 1=19837279054287614907/13229384281783336435712 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge7Depth8Band1NormSpin4
