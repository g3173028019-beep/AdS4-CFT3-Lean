import AdS4CFT3.MellinOddKKTwist29NormalizedP5Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Disjoint new actual original normalized τ29 p5,q=9,l=3,
radial shell 2, spin offsets 7 through 7. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth9Band2NormShell2Spin7
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 5 9 3 2 7 1=-86862334633445/199186717247342116864 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth9Band2NormShell2Spin7
