import AdS4CFT3.MellinOddKKTwist27NormalizedP3Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Disjoint bounded actual p3,q=12,l=0 normalized radial trace,
shell 3, offsets 2 through 3. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band2Shell3Spin2
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 12 0 3 2 2=1105330950079046010440282367/18068637849706877554099221438660608 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band2Shell3Spin2
