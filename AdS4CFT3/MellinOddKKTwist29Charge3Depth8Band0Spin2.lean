import AdS4CFT3.MellinOddKKTwist29NormalizedP3GridCore
/-! Disjoint new original normalized τ29 p3,q=8,l=5
radial shell 0, spin offsets 2 through 3. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth8Band0Spin2
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 8 5 0 2 2=13128911090783153398447/98256952203054151791909273600 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth8Band0Spin2
