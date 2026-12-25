import AdS4CFT3.MellinOddKKTwist29NormalizedP3GridCore
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Disjoint new actual original normalized τ29 p3,q=12,l=1,
radial shell 3, spin offsets 0 through 1. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band2NormShell3Spin0
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 12 1 3 0 2=-155776363584692035997847625/535772509144945774182446732935168 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band2NormShell3Spin0
