import AdS4CFT3.MellinOddKKTwist29NormalizedP3GridCore
/-! Disjoint new original normalized τ29 p3,q=13,l=0
radial shell 1, spin offsets 8 through 8. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth13Band1Spin8
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 13 0 1 8 1=105026467111741285512935/6678665144898564599906298329300992 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth13Band1Spin8
