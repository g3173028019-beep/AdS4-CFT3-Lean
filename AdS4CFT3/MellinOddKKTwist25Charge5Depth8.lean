import AdS4CFT3.MellinOddKKTwist25Charge5Depth8Band0
import AdS4CFT3.MellinOddKKTwist25Charge5Depth8Band1
import AdS4CFT3.MellinOddKKTwist25Charge5Depth8Band2
import AdS4CFT3.MellinOddKKTwist25Charge5Depth8Band4
import AdS4CFT3.MellinOddKKTwist25Charge5Depth8Band6
/-!
# Assemble the complete τ=25, p=5, (q,l)=(8,2) physical residual

Every band is its own already proved contribution. The endpoint
checks only the q+1-term source, absolute Ward head, and rational
sum. None of the certified ancestor traces is evaluated again.
-/
namespace AdS4CFT3.MellinOddKKTwist25Charge5Depth8
open MellinOddKKTwist25SourceGrid (next5 row5)
open MellinOddKKClosedTrialRows (trial)
open MellinOddKKClosedRadialBands (band trial_band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original:trial next5 5 8 2=row5 8:=by
  rw [trial_band]
  have H:band next5 5 8 2 0 1 + band next5 5 8 2 1 1 + band next5 5 8 2 2 2 + band next5 5 8 2 4 2 + band next5 5 8 2 6 2=band next5 5 8 2 0 8:=by
    rw [←MellinOddKKClosedRadialBands.append next5 5 8 2 0 1 1,
      ←MellinOddKKClosedRadialBands.append next5 5 8 2 0 2 2,
      ←MellinOddKKClosedRadialBands.append next5 5 8 2 0 4 2,
      ←MellinOddKKClosedRadialBands.append next5 5 8 2 0 6 2]
  rw [←H,MellinOddKKTwist25Charge5Depth8Band0.measured,
    MellinOddKKTwist25Charge5Depth8Band1.measured,
    MellinOddKKTwist25Charge5Depth8Band2.measured,
    MellinOddKKTwist25Charge5Depth8Band4.measured,
    MellinOddKKTwist25Charge5Depth8Band6.measured]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwist25Charge5Depth8
