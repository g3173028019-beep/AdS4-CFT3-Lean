import AdS4CFT3.MellinOddKKTwist27NormalizedP3Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! The exact original normalized τ27 p3 q=7 radial shell 1,
half-spin offsets 2 through 3, evaluated as a bounded strip. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth7Band1Spin2
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:strip grid 3 7 5 1 2 2=35377733707145388153042565/4990891991647780526509522944:=by decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth7Band1Spin2
