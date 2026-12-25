import AdS4CFT3.MellinOddKKTwist29NormalizedP3GridCore
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Disjoint new actual original normalized τ29 p3,q=12,l=1,
radial shell 3, spin offsets 7 through 7. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band2NormShell3Spin7
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 12 1 3 7 1=-108915930584821329475/121422130005702495028392230912 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band2NormShell3Spin7
