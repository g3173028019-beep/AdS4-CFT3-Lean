import AdS4CFT3.MellinOddKKTwist27NormalizedP3Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Disjoint bounded actual p3,q=11,l=1 normalized radial trace,
shell 3, offsets 6 through 6. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band2Shell3Spin6
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 11 1 3 6 1=23023524213794857415/2279577709077403429679136768 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band2Shell3Spin6
