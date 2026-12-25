import AdS4CFT3.MellinOddKKTwist27NormalizedP3Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Bounded actual τ27 radial ancestor strip at p=3,q=11, l=1;
shell 1, offsets 2 through 3. Exact dimensionless trace;
the original physical normalization and radial projector are unchanged. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band1Spin2
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 11 1 1 2 2=1976853390063239090452275/1119585410447265105624413765632 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band1Spin2
