import AdS4CFT3.MellinOddKKTwist27NormalizedP3Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Disjoint bounded actual p3,q=9,l=3 normalized radial trace,
shell 3, offsets 0 through 1. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth9Band2Shell3Spin0
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 9 3 3 0 2=-1352518729310175910149375/13613780871128550247504019456 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth9Band2Shell3Spin0
