import AdS4CFT3.MellinOddKKTwist27NormalizedP3Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Disjoint bounded actual p3,q=10,l=2 normalized radial trace,
shell 2, offsets 6 through 6. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band2Shell2Spin6
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 10 2 2 6 1=167309898374726055/266057155587932239691776 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band2Shell2Spin6
