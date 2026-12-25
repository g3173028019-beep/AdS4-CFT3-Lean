import AdS4CFT3.MellinOddKKTwist25Charge3Depth10Band0
import AdS4CFT3.MellinOddKKTwist25Charge3Depth10Band1
import AdS4CFT3.MellinOddKKTwist25Charge3Depth10Band2
import AdS4CFT3.MellinOddKKTwist25Charge3Depth10Band4
import AdS4CFT3.MellinOddKKTwist25Charge3Depth10Band6
import AdS4CFT3.MellinOddKKTwist25Charge3Depth10Band9
/-!
# Assemble the complete τ=25, p=3, (q,l)=(10,1) physical residual

Every band is its own already proved contribution. The endpoint
checks only the q+1-term source, absolute Ward head, and rational
sum. None of the certified ancestor traces is evaluated again.
-/
namespace AdS4CFT3.MellinOddKKTwist25Charge3Depth10
open MellinOddKKTwist25SourceGrid (next3 row3)
open MellinOddKKClosedTrialRows (trial)
open MellinOddKKClosedRadialBands (band trial_band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original:trial next3 3 10 1=row3 10:=by
  rw [trial_band]
  have H:band next3 3 10 1 0 1 + band next3 3 10 1 1 1 + band next3 3 10 1 2 2 + band next3 3 10 1 4 2 + band next3 3 10 1 6 3 + band next3 3 10 1 9 1=band next3 3 10 1 0 10:=by
    rw [←MellinOddKKClosedRadialBands.append next3 3 10 1 0 1 1,
      ←MellinOddKKClosedRadialBands.append next3 3 10 1 0 2 2,
      ←MellinOddKKClosedRadialBands.append next3 3 10 1 0 4 2,
      ←MellinOddKKClosedRadialBands.append next3 3 10 1 0 6 3,
      ←MellinOddKKClosedRadialBands.append next3 3 10 1 0 9 1]
  rw [←H,MellinOddKKTwist25Charge3Depth10Band0.measured,
    MellinOddKKTwist25Charge3Depth10Band1.measured,
    MellinOddKKTwist25Charge3Depth10Band2.measured,
    MellinOddKKTwist25Charge3Depth10Band4.measured,
    MellinOddKKTwist25Charge3Depth10Band6.measured,
    MellinOddKKTwist25Charge3Depth10Band9.measured]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwist25Charge3Depth10
