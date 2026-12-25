import AdS4CFT3.MellinOddKKTwist29NormalizedP5Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Disjoint new actual original normalized τ29 p5,q=10,l=2,
radial shell 5, spin offsets 0 through 1. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band4NormShell5Spin0
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 5 10 2 5 0 2=1148481504525702745567490475/1230818099682862222972081288511488 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band4NormShell5Spin0
