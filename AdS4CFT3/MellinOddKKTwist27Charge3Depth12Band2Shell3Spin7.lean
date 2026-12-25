import AdS4CFT3.MellinOddKKTwist27NormalizedP3Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Disjoint bounded actual p3,q=12,l=0 normalized radial trace,
shell 3, offsets 7 through 7. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band2Shell3Spin7
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 12 0 3 7 1=-7678230066223613403/405258259391538387498513203200 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band2Shell3Spin7
