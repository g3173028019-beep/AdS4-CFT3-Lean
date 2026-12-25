import AdS4CFT3.MellinOddKKTwist29NormalizedP3GridCore
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Disjoint new actual original normalized τ29 p3,q=13,l=0,
radial shell 3, spin offsets 10 through 10. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth13Band2NormShell3Spin10
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 13 0 3 10 1=8580585478199/3224952475408130130296438784 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth13Band2NormShell3Spin10
