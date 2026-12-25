import AdS4CFT3.MellinOddKKTwist27NormalizedP3Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Bounded actual τ27 radial ancestor strip at p=3,q=9, l=3;
shell 1, offsets 5 through 5. Exact dimensionless trace;
the original physical normalization and radial projector are unchanged. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth9Band1Spin5
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 9 3 1 5 1=-10376241143106345/128262728493744259072 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth9Band1Spin5
