import AdS4CFT3.MellinOddKKTwist27NormalizedP3Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Bounded actual τ27 radial ancestor strip at p=3,q=12, l=0;
shell 0, offsets 4 through 4. Exact dimensionless trace;
the original physical normalization and radial projector are unchanged. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band0Spin4
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 12 0 0 4 1=65213782822940689308585375/6981094856457461047184916006043648 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band0Spin4
