import AdS4CFT3.MellinOddKKTwist27NormalizedP3Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Disjoint bounded actual p3,q=11,l=1 normalized radial trace,
shell 2, offsets 0 through 1. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band2Shell2Spin0
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 11 1 2 0 2=-4410944894615892172740875/2769359104207297580979619627008 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band2Shell2Spin0
