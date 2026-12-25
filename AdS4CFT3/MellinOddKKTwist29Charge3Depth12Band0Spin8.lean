import AdS4CFT3.MellinOddKKTwist29NormalizedP3GridCore
/-! Disjoint new original normalized τ29 p3,q=12,l=1
radial shell 0, spin offsets 8 through 8. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band0Spin8
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 12 1 0 8 1=29939339123622170775/9603626430788405379897229312 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band0Spin8
