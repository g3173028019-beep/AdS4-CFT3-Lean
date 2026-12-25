import AdS4CFT3.MellinOddKKTwist29NormalizedP3GridCore
/-! Disjoint new original normalized τ29 p3,q=10,l=3
radial shell 0, spin offsets 6 through 6. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth10Band0Spin6
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 10 3 0 6 1=816045951217837879695/41132921464512417749794816 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth10Band0Spin6
