import AdS4CFT3.MellinOddKKTwist29NormalizedP7Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Actual new τ29 p7,q=9,l=2 disjoint original normalized
radial shell 0, spin offsets 2 through 3. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge7Depth9Band0NormSpin2
open MellinOddKKTwist29NormalizedP7Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 7 9 2 0 2 2=51520316527795101731315164125/312899139542018598888632383176704 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge7Depth9Band0NormSpin2
