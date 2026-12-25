import AdS4CFT3.MellinOddKKTwist27NormalizedP3Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Bounded actual τ27 radial ancestor strip at p=3,q=11, l=1;
shell 0, offsets 0 through 1. Exact dimensionless trace;
the original physical normalization and radial projector are unchanged. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band0Spin0
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 11 1 0 0 2=-898042610800916985/819376701638067718455296 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band0Spin0
