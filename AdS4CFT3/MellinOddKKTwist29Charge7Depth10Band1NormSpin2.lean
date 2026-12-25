import AdS4CFT3.MellinOddKKTwist29NormalizedP7Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Actual new τ29 p7,q=10,l=1 disjoint original normalized
radial shell 1, spin offsets 2 through 3. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge7Depth10Band1NormSpin2
open MellinOddKKTwist29NormalizedP7Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured : strip grid 7 10 1 1 2 2=9994927125690951064426090125/198447282947801398807851532550144 := by
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge7Depth10Band1NormSpin2
