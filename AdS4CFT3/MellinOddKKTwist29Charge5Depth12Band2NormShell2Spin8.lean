import AdS4CFT3.MellinOddKKTwist29NormalizedP5Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Disjoint new actual original normalized τ29 p5,q=12,l=0,
radial shell 2, spin offsets 8 through 8. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band2NormShell2Spin8
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 5 12 0 2 8 1=215097207841635082821/9688990373924423582877829038080 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band2NormShell2Spin8
