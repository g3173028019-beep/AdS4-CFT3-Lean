import AdS4CFT3.MellinOddKKTwist27NormalizedP3Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! The exact original normalized τ27 p3 q=7 radial shell 0,
half-spin offsets 4 through 5, evaluated as a bounded strip. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth7Band0Spin4
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:strip grid 3 7 5 0 4 2=14938862445916903472823/1939663877643943542784000:=by decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth7Band0Spin4
