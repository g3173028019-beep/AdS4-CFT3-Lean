import AdS4CFT3.MellinOddKKTwist25Charge3Depth11Band0
import AdS4CFT3.MellinOddKKTwist25Charge3Depth11Band1
import AdS4CFT3.MellinOddKKTwist25Charge3Depth11Band2
import AdS4CFT3.MellinOddKKTwist25Charge3Depth11Band4
import AdS4CFT3.MellinOddKKTwist25Charge3Depth11Band6
import AdS4CFT3.MellinOddKKTwist25Charge3Depth11Band9
/-!
# Assemble the complete τ=25, p=3, (q,l)=(11,0) physical residual

Every band is its own already proved contribution. The endpoint
checks only the q+1-term source, absolute Ward head, and rational
sum. None of the certified ancestor traces is evaluated again.
-/
namespace AdS4CFT3.MellinOddKKTwist25Charge3Depth11
open MellinOddKKTwist25SourceGrid (next3 row3)
open MellinOddKKClosedTrialRows (trial)
open MellinOddKKClosedRadialBands (band trial_band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original:trial next3 3 11 0=row3 11:=by
  rw [trial_band]
  have H:band next3 3 11 0 0 1 + band next3 3 11 0 1 1 + band next3 3 11 0 2 2 + band next3 3 11 0 4 2 + band next3 3 11 0 6 3 + band next3 3 11 0 9 2=band next3 3 11 0 0 11:=by
    rw [←MellinOddKKClosedRadialBands.append next3 3 11 0 0 1 1,
      ←MellinOddKKClosedRadialBands.append next3 3 11 0 0 2 2,
      ←MellinOddKKClosedRadialBands.append next3 3 11 0 0 4 2,
      ←MellinOddKKClosedRadialBands.append next3 3 11 0 0 6 3,
      ←MellinOddKKClosedRadialBands.append next3 3 11 0 0 9 2]
  rw [←H,MellinOddKKTwist25Charge3Depth11Band0.measured,
    MellinOddKKTwist25Charge3Depth11Band1.measured,
    MellinOddKKTwist25Charge3Depth11Band2.measured,
    MellinOddKKTwist25Charge3Depth11Band4.measured,
    MellinOddKKTwist25Charge3Depth11Band6.measured,
    MellinOddKKTwist25Charge3Depth11Band9.measured]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwist25Charge3Depth11
