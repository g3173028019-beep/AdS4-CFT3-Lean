import AdS4CFT3.MellinOddKKTwist29NormalizedP5Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Disjoint new actual original normalized τ29 p5,q=11,l=1,
radial shell 3, spin offsets 6 through 6. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth11Band2NormShell3Spin6
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 5 11 1 3 6 1=58478947107680324396821/1831824742570086333637839552512 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth11Band2NormShell3Spin6
