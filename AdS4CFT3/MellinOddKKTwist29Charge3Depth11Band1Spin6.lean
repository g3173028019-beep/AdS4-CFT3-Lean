import AdS4CFT3.MellinOddKKTwist29NormalizedP3GridCore
/-! Disjoint new original normalized τ29 p3,q=11,l=2
radial shell 1, spin offsets 6 through 6. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band1Spin6
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 11 2 1 6 1=270169765786906984375/239318815793526794180624384 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band1Spin6
