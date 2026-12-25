import AdS4CFT3.MellinOddKKTwist29NormalizedP3GridCore
/-! Disjoint new original normalized τ29 p3,q=9,l=4
radial shell 0, spin offsets 6 through 6. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth9Band0Spin6
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 9 4 0 6 1=5056147520163697005/32650631175874663153664 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth9Band0Spin6
