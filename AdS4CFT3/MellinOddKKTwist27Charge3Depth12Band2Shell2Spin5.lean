import AdS4CFT3.MellinOddKKTwist27NormalizedP3Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Disjoint bounded actual p3,q=12,l=0 normalized radial trace,
shell 2, offsets 5 through 5. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band2Shell2Spin5
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 12 0 2 5 1=-3382093969827692750001976599/1206559480322632504751737317904875520 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band2Shell2Spin5
