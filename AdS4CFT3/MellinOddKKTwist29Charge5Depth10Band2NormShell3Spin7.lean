import AdS4CFT3.MellinOddKKTwist29NormalizedP5Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Disjoint new actual original normalized τ29 p5,q=10,l=2,
radial shell 3, spin offsets 7 through 7. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band2NormShell3Spin7
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 5 10 2 3 7 1=-47585624963285493/3481783817483540202782720 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band2NormShell3Spin7
