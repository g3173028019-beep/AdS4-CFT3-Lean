import AdS4CFT3.MellinOddKKTwist29NormalizedP3GridCore
/-! Disjoint new original normalized τ29 p3,q=13,l=0
radial shell 0, spin offsets 5 through 5. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth13Band0Spin5
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 13 0 0 5 1=-686199892524878386058763987/677391397684646542901039591812235264 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth13Band0Spin5
