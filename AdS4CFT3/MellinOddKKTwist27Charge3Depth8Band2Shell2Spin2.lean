import AdS4CFT3.MellinOddKKTwist27NormalizedP3Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Disjoint bounded actual p3,q=8,l=4 normalized radial trace,
shell 2, offsets 2 through 3. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band2Shell2Spin2
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 8 4 2 2 2=17906374262858442569686238125/17737215726231910410223104294912 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band2Shell2Spin2
