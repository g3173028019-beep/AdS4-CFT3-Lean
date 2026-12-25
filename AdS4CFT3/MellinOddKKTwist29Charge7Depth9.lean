import AdS4CFT3.MellinOddKKTwist29Charge7Depth9Band0
import AdS4CFT3.MellinOddKKTwist29Charge7Depth9Band1
import AdS4CFT3.MellinOddKKTwist29Charge7Depth9Band2
import AdS4CFT3.MellinOddKKTwist29Charge7Depth9Band4
import AdS4CFT3.MellinOddKKTwist29Charge7Depth9Band6
/-!
# Assemble the complete τ=29, p=7, (q,l)=(9,2) physical residual

Every band is its own already proved contribution. The endpoint
checks only the q+1-term source, absolute Ward head, and rational
sum. None of the certified ancestor traces is evaluated again.
-/
namespace AdS4CFT3.MellinOddKKTwist29Charge7Depth9
open MellinOddKKTwist29SourceGrid (next7 row7)
open MellinOddKKClosedTrialRows (trial)
open MellinOddKKClosedRadialBands (band trial_band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original:trial next7 7 9 2=row7 9:=by
  rw [trial_band]
  have H:band next7 7 9 2 0 1 + band next7 7 9 2 1 1 + band next7 7 9 2 2 2 + band next7 7 9 2 4 2 + band next7 7 9 2 6 3=band next7 7 9 2 0 9:=by
    rw [←MellinOddKKClosedRadialBands.append next7 7 9 2 0 1 1,
      ←MellinOddKKClosedRadialBands.append next7 7 9 2 0 2 2,
      ←MellinOddKKClosedRadialBands.append next7 7 9 2 0 4 2,
      ←MellinOddKKClosedRadialBands.append next7 7 9 2 0 6 3]
  rw [←H,MellinOddKKTwist29Charge7Depth9Band0.measured,
    MellinOddKKTwist29Charge7Depth9Band1.measured,
    MellinOddKKTwist29Charge7Depth9Band2.measured,
    MellinOddKKTwist29Charge7Depth9Band4.measured,
    MellinOddKKTwist29Charge7Depth9Band6.measured]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwist29Charge7Depth9
