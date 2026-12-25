import AdS4CFT3.MellinOddKKTwist29NormalizedP3GridCore
/-! Disjoint new original normalized τ29 p3,q=9,l=4
radial shell 0, spin offsets 0 through 1. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth9Band0Spin0
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 9 4 0 0 2=-133287335110379587042125/224435805602327778983673856 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth9Band0Spin0
