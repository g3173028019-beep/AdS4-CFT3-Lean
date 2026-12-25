import AdS4CFT3.MellinOddKKTwist27NormalizedP3Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Disjoint bounded actual p3,q=9,l=3 normalized radial trace,
shell 3, offsets 4 through 4. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth9Band2Shell3Spin4
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 9 3 3 4 1=31106957076326761851/1348526303593808338616320 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth9Band2Shell3Spin4
