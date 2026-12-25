import AdS4CFT3.MellinOddKKTwist29NormalizedP3GridCore
/-! Disjoint new original normalized τ29 p3,q=12,l=1
radial shell 1, spin offsets 4 through 4. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band1Spin4
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 12 1 1 4 1=2653888860255137461868525625/6624096476701147753528432334471168 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band1Spin4
