import AdS4CFT3.MellinOddKKTwist29NormalizedP3GridCore
/-! Disjoint new original normalized τ29 p3,q=13,l=0
radial shell 1, spin offsets 4 through 4. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth13Band1Spin4
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 13 0 1 4 1=137757920606803572737821875/30790518076574842859138163264192512 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth13Band1Spin4
