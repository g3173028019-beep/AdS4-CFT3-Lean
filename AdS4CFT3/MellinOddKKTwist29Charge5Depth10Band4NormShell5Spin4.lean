import AdS4CFT3.MellinOddKKTwist29NormalizedP5Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Disjoint new actual original normalized τ29 p5,q=10,l=2,
radial shell 5, spin offsets 4 through 4. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band4NormShell5Spin4
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 5 10 2 5 4 1=15746275196116581245675/35482146276353879714549465088 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band4NormShell5Spin4
