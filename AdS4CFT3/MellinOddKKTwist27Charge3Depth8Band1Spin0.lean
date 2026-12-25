import AdS4CFT3.MellinOddKKTwist27NormalizedP3Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! The exact original normalized τ27 p3 q=8 radial shell 1,
half-spin offsets 0 through 1, evaluated as a bounded strip. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band1Spin0
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:strip grid 3 8 4 1 0 2=-168153714501508850255625/75752357788473650025857024:=by decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band1Spin0
