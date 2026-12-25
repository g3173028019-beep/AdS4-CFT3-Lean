import AdS4CFT3.MellinOddKKTwist25Charge3Depth9Band0
import AdS4CFT3.MellinOddKKTwist25Charge3Depth9Band1
import AdS4CFT3.MellinOddKKTwist25Charge3Depth9Band2
import AdS4CFT3.MellinOddKKTwist25Charge3Depth9Band4
import AdS4CFT3.MellinOddKKTwist25Charge3Depth9Band6
/-!
# Assemble the complete τ=25, p=3, (q,l)=(9,2) physical residual

Every band is its own already proved contribution. The endpoint
checks only the q+1-term source, absolute Ward head, and rational
sum. None of the certified ancestor traces is evaluated again.
-/
namespace AdS4CFT3.MellinOddKKTwist25Charge3Depth9
open MellinOddKKTwist25SourceGrid (next3 row3)
open MellinOddKKClosedTrialRows (trial)
open MellinOddKKClosedRadialBands (band trial_band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original:trial next3 3 9 2=row3 9:=by
  rw [trial_band]
  have H:band next3 3 9 2 0 1 + band next3 3 9 2 1 1 + band next3 3 9 2 2 2 + band next3 3 9 2 4 2 + band next3 3 9 2 6 3=band next3 3 9 2 0 9:=by
    rw [←MellinOddKKClosedRadialBands.append next3 3 9 2 0 1 1,
      ←MellinOddKKClosedRadialBands.append next3 3 9 2 0 2 2,
      ←MellinOddKKClosedRadialBands.append next3 3 9 2 0 4 2,
      ←MellinOddKKClosedRadialBands.append next3 3 9 2 0 6 3]
  rw [←H,MellinOddKKTwist25Charge3Depth9Band0.measured,
    MellinOddKKTwist25Charge3Depth9Band1.measured,
    MellinOddKKTwist25Charge3Depth9Band2.measured,
    MellinOddKKTwist25Charge3Depth9Band4.measured,
    MellinOddKKTwist25Charge3Depth9Band6.measured]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwist25Charge3Depth9
