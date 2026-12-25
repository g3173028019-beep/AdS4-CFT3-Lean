import AdS4CFT3.MellinOddKKTwist27NormalizedP3Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Disjoint bounded actual p3,q=10,l=2 normalized radial trace,
shell 3, offsets 2 through 3. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band2Shell3Spin2
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 10 2 3 2 2=174075295324099934395853475/11326665684778953805923344187392 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band2Shell3Spin2
