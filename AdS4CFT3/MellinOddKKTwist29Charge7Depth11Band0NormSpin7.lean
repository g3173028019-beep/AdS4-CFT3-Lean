import AdS4CFT3.MellinOddKKTwist29NormalizedP7Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Actual new τ29 p7,q=11,l=0 disjoint original normalized
radial shell 0, spin offsets 7 through 7. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge7Depth11Band0NormSpin7
open MellinOddKKTwist29NormalizedP7Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 7 11 0 0 7 1=-14507915450338990159475/11879601087814829610603418484736 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge7Depth11Band0NormSpin7
