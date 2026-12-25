import AdS4CFT3.MellinOddKKTwist29NormalizedP7Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Actual new τ29 p7,q=11,l=0 disjoint original normalized
radial shell 1, spin offsets 9 through 9. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge7Depth11Band1NormSpin9
open MellinOddKKTwist29NormalizedP7Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 7 11 0 1 9 1=-3187193002997209/343353863741660330043899904 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge7Depth11Band1NormSpin9
