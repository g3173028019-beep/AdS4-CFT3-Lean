import AdS4CFT3.MellinOddKKTwist29NormalizedP3GridCore
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Disjoint new actual original normalized τ29 p3,q=11,l=2,
radial shell 2, spin offsets 5 through 5. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band2NormShell2Spin5
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 3 11 2 2 5 1=-3569022330061245088009375/1958726215613530183292229255168 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band2NormShell2Spin5
