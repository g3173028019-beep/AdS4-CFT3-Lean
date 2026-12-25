import AdS4CFT3.MellinOddKKTwist25Charge5Depth9Band0
import AdS4CFT3.MellinOddKKTwist25Charge5Depth9Band1
import AdS4CFT3.MellinOddKKTwist25Charge5Depth9Band2
import AdS4CFT3.MellinOddKKTwist25Charge5Depth9Band4
import AdS4CFT3.MellinOddKKTwist25Charge5Depth9Band6
/-!
# Assemble the complete τ=25, p=5, (q,l)=(9,1) physical residual

Every band is its own already proved contribution. The endpoint
checks only the q+1-term source, absolute Ward head, and rational
sum. None of the certified ancestor traces is evaluated again.
-/
namespace AdS4CFT3.MellinOddKKTwist25Charge5Depth9
open MellinOddKKTwist25SourceGrid (next5 row5)
open MellinOddKKClosedTrialRows (trial)
open MellinOddKKClosedRadialBands (band trial_band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original:trial next5 5 9 1=row5 9:=by
  rw [trial_band]
  have H:band next5 5 9 1 0 1 + band next5 5 9 1 1 1 + band next5 5 9 1 2 2 + band next5 5 9 1 4 2 + band next5 5 9 1 6 3=band next5 5 9 1 0 9:=by
    rw [←MellinOddKKClosedRadialBands.append next5 5 9 1 0 1 1,
      ←MellinOddKKClosedRadialBands.append next5 5 9 1 0 2 2,
      ←MellinOddKKClosedRadialBands.append next5 5 9 1 0 4 2,
      ←MellinOddKKClosedRadialBands.append next5 5 9 1 0 6 3]
  rw [←H,MellinOddKKTwist25Charge5Depth9Band0.measured,
    MellinOddKKTwist25Charge5Depth9Band1.measured,
    MellinOddKKTwist25Charge5Depth9Band2.measured,
    MellinOddKKTwist25Charge5Depth9Band4.measured,
    MellinOddKKTwist25Charge5Depth9Band6.measured]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwist25Charge5Depth9
