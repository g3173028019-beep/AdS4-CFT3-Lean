import AdS4CFT3.MellinOddKKTwist29NormalizedP3GridCore
/-! Disjoint new original normalized τ29 p3,q=8,l=5
radial shell 1, spin offsets 5 through 5. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth8Band1Spin5
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 8 5 1 5 1=-10627326476890282287/9255286285440741539840 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth8Band1Spin5
