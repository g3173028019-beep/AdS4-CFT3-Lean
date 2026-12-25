import AdS4CFT3.MellinOddKKTwist27NormalizedP3Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Single original physical normalized ancestor at p3,q=8,l=4,
shell 0, spin offset 4, split after the parent strip's time bound. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band0Spin4Offset4
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 8 4 0 4 1=35696825483523180625/16017608972984591056896 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band0Spin4Offset4
