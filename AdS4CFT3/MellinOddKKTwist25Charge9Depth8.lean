import AdS4CFT3.MellinOddKKTwist25Charge9Depth8Band0
import AdS4CFT3.MellinOddKKTwist25Charge9Depth8Band1
import AdS4CFT3.MellinOddKKTwist25Charge9Depth8Band2
import AdS4CFT3.MellinOddKKTwist25Charge9Depth8Band4
import AdS4CFT3.MellinOddKKTwist25Charge9Depth8Band6
/-!
# Assemble the complete τ=25, p=9, (q,l)=(8,0) physical residual

Every band is its own already proved contribution. The endpoint
checks only the q+1-term source, absolute Ward head, and rational
sum. None of the certified ancestor traces is evaluated again.
-/
namespace AdS4CFT3.MellinOddKKTwist25Charge9Depth8
open MellinOddKKTwist25SourceGrid (next9 row9)
open MellinOddKKClosedTrialRows (trial)
open MellinOddKKClosedRadialBands (band trial_band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original:trial next9 9 8 0=row9 8:=by
  rw [trial_band]
  have H:band next9 9 8 0 0 1 + band next9 9 8 0 1 1 + band next9 9 8 0 2 2 + band next9 9 8 0 4 2 + band next9 9 8 0 6 2=band next9 9 8 0 0 8:=by
    rw [←MellinOddKKClosedRadialBands.append next9 9 8 0 0 1 1,
      ←MellinOddKKClosedRadialBands.append next9 9 8 0 0 2 2,
      ←MellinOddKKClosedRadialBands.append next9 9 8 0 0 4 2,
      ←MellinOddKKClosedRadialBands.append next9 9 8 0 0 6 2]
  rw [←H,MellinOddKKTwist25Charge9Depth8Band0.measured,
    MellinOddKKTwist25Charge9Depth8Band1.measured,
    MellinOddKKTwist25Charge9Depth8Band2.measured,
    MellinOddKKTwist25Charge9Depth8Band4.measured,
    MellinOddKKTwist25Charge9Depth8Band6.measured]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwist25Charge9Depth8
