import AdS4CFT3.MellinOddKKTwist27NormalizedP3Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! The exact original normalized τ27 p3 q=6 radial shell 1,
half-spin offsets 2 through 3, evaluated as a bounded strip. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth6Band1Spin2
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:strip grid 3 6 6 1 2 2=4715722831528603761165/142496021296913995268096:=by decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth6Band1Spin2
