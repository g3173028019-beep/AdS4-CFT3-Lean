import AdS4CFT3.MellinOddKKTwist25Charge3Depth8Band0
import AdS4CFT3.MellinOddKKTwist25Charge3Depth8Band1
import AdS4CFT3.MellinOddKKTwist25Charge3Depth8Band2
import AdS4CFT3.MellinOddKKTwist25Charge3Depth8Band4
import AdS4CFT3.MellinOddKKTwist25Charge3Depth8Band6
/-!
# Assemble the complete τ=25, p=3, (q,l)=(8,3) physical residual

Every band is its own already proved contribution. The endpoint
checks only the q+1-term source, absolute Ward head, and rational
sum. None of the certified ancestor traces is evaluated again.
-/
namespace AdS4CFT3.MellinOddKKTwist25Charge3Depth8
open MellinOddKKTwist25SourceGrid (next3 row3)
open MellinOddKKClosedTrialRows (trial)
open MellinOddKKClosedRadialBands (band trial_band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original:trial next3 3 8 3=row3 8:=by
  rw [trial_band]
  have H:band next3 3 8 3 0 1 + band next3 3 8 3 1 1 + band next3 3 8 3 2 2 + band next3 3 8 3 4 2 + band next3 3 8 3 6 2=band next3 3 8 3 0 8:=by
    rw [←MellinOddKKClosedRadialBands.append next3 3 8 3 0 1 1,
      ←MellinOddKKClosedRadialBands.append next3 3 8 3 0 2 2,
      ←MellinOddKKClosedRadialBands.append next3 3 8 3 0 4 2,
      ←MellinOddKKClosedRadialBands.append next3 3 8 3 0 6 2]
  rw [←H,MellinOddKKTwist25Charge3Depth8Band0.measured,
    MellinOddKKTwist25Charge3Depth8Band1.measured,
    MellinOddKKTwist25Charge3Depth8Band2.measured,
    MellinOddKKTwist25Charge3Depth8Band4.measured,
    MellinOddKKTwist25Charge3Depth8Band6.measured]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwist25Charge3Depth8
