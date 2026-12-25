import AdS4CFT3.MellinOddKKTwist29NormalizedP3GridCore
/-! Disjoint new original normalized τ29 p3,q=9,l=4
radial shell 0, spin offsets 7 through 7. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth9Band0Spin7
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 9 4 0 7 1=-21206585838670925/623494095011867262976 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth9Band0Spin7
