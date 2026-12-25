import AdS4CFT3.MellinOddKKTwist29NormalizedP3GridCore
/-! Disjoint new original normalized τ29 p3,q=11,l=2
radial shell 0, spin offsets 11 through 11. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band0Spin11
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 11 2 0 11 1=-935125375/18446744073709551616 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band0Spin11
