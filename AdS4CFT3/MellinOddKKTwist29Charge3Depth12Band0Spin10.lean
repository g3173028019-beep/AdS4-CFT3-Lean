import AdS4CFT3.MellinOddKKTwist29NormalizedP3GridCore
/-! Disjoint new original normalized τ29 p3,q=12,l=1
radial shell 0, spin offsets 10 through 10. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band0Spin10
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 12 1 0 10 1=271846983249611/4179294337339636014120960 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band0Spin10
