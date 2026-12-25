import AdS4CFT3.MellinOddKKTwist29NormalizedP3GridCore
/-! Disjoint new original normalized τ29 p3,q=9,l=4
radial shell 1, spin offsets 2 through 3. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth9Band1Spin2
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 9 4 1 2 2=1317506693463451312529118125/5156524851616281886039398678528 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth9Band1Spin2
