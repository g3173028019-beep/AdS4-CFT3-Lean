import AdS4CFT3.MellinOddKKTwist29NormalizedP3GridCore
/-! Disjoint new original normalized τ29 p3,q=11,l=2
radial shell 0, spin offsets 2 through 3. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band0Spin2
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 11 2 0 2 2=26169664997185344337561875/23235032284347138166075496071168 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band0Spin2
