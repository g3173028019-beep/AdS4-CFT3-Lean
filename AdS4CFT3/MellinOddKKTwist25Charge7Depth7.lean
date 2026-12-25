import AdS4CFT3.MellinOddKKTwist25Charge7Depth7Band0
import AdS4CFT3.MellinOddKKTwist25Charge7Depth7Band1
import AdS4CFT3.MellinOddKKTwist25Charge7Depth7Band2
import AdS4CFT3.MellinOddKKTwist25Charge7Depth7Band4
import AdS4CFT3.MellinOddKKTwist25Charge7Depth7Band6
/-!
# Assemble the complete τ=25, p=7, (q,l)=(7,2) physical residual

Every band is its own already proved contribution. The endpoint
checks only the q+1-term source, absolute Ward head, and rational
sum. None of the certified ancestor traces is evaluated again.
-/
namespace AdS4CFT3.MellinOddKKTwist25Charge7Depth7
open MellinOddKKTwist25SourceGrid (next7 row7)
open MellinOddKKClosedTrialRows (trial)
open MellinOddKKClosedRadialBands (band trial_band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original:trial next7 7 7 2=row7 7:=by
  rw [trial_band]
  have H:band next7 7 7 2 0 1 + band next7 7 7 2 1 1 + band next7 7 7 2 2 2 + band next7 7 7 2 4 2 + band next7 7 7 2 6 1=band next7 7 7 2 0 7:=by
    rw [←MellinOddKKClosedRadialBands.append next7 7 7 2 0 1 1,
      ←MellinOddKKClosedRadialBands.append next7 7 7 2 0 2 2,
      ←MellinOddKKClosedRadialBands.append next7 7 7 2 0 4 2,
      ←MellinOddKKClosedRadialBands.append next7 7 7 2 0 6 1]
  rw [←H,MellinOddKKTwist25Charge7Depth7Band0.measured,
    MellinOddKKTwist25Charge7Depth7Band1.measured,
    MellinOddKKTwist25Charge7Depth7Band2.measured,
    MellinOddKKTwist25Charge7Depth7Band4.measured,
    MellinOddKKTwist25Charge7Depth7Band6.measured]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwist25Charge7Depth7
