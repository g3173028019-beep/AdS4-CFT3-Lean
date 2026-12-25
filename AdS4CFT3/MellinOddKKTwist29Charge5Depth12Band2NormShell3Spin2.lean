import AdS4CFT3.MellinOddKKTwist29NormalizedP5Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Disjoint new actual original normalized τ29 p5,q=12,l=0,
radial shell 3, spin offsets 2 through 3. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band2NormShell3Spin2
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 5 12 0 3 2 2=164704625201244571580771928315/539181267769176400560932613938741248 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band2NormShell3Spin2
