import AdS4CFT3.MellinOddKKTwist29NormalizedP7Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Actual new τ29 p7,q=10,l=1 disjoint original normalized
radial shell 0, spin offsets 5 through 5. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge7Depth10Band0NormSpin5
open MellinOddKKTwist29NormalizedP7Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 7 10 1 0 5 1=-4281942507561821660307075/1721647093353759396804369055744 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge7Depth10Band0NormSpin5
