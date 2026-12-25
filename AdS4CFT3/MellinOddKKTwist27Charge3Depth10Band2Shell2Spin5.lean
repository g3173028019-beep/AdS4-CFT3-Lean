import AdS4CFT3.MellinOddKKTwist27NormalizedP3Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Disjoint bounded actual p3,q=10,l=2 normalized radial trace,
shell 2, offsets 5 through 5. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band2Shell2Spin5
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 10 2 2 5 1=-696330860137538775475/202172708241015914247487488 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band2Shell2Spin5
