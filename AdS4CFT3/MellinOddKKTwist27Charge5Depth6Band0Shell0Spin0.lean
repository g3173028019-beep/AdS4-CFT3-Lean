import AdS4CFT3.MellinOddKKDirectNormalizedBands
import AdS4CFT3.MellinOddKKTwist27SourceGrid
/-! Actual τ=27, p=5, radial shell 0, ancestor spins 5..6 in half-spin units.
Only this previously unverified bounded strip of the genuine physical descendant is evaluated. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge5Depth6Band0Shell0Spin0
open MellinOddKKTwist27SourceGrid (next5)
open MellinOddKKClosedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:strip next5 5 6 5 0 0 2=-23022933070718257198665/1011119223610167360582534037504:=by
  rw [←MellinOddKKDirectNormalizedBands.strip_same next5 5 6 5 0 0 2 (by norm_num)]
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge5Depth6Band0Shell0Spin0
