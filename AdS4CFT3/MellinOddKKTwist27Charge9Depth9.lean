import AdS4CFT3.MellinOddKKTwist27Charge9Depth9Band0
import AdS4CFT3.MellinOddKKTwist27Charge9Depth9Band1
import AdS4CFT3.MellinOddKKTwist27Charge9Depth9Band2
import AdS4CFT3.MellinOddKKTwist27Charge9Depth9Band4
import AdS4CFT3.MellinOddKKTwist27Charge9Depth9Band6
/-!
# Assemble the complete τ=27, p=9, (q,l)=(9,0) physical residual

Every band is its own already proved contribution. The endpoint
checks only the q+1-term source, absolute Ward head, and rational
sum. None of the certified ancestor traces is evaluated again.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge9Depth9
open MellinOddKKTwist27SourceGrid (next9 row9)
open MellinOddKKClosedTrialRows (trial)
open MellinOddKKClosedRadialBands (band trial_band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original:trial next9 9 9 0=row9 9:=by
  rw [trial_band]
  have H:band next9 9 9 0 0 1 + band next9 9 9 0 1 1 + band next9 9 9 0 2 2 + band next9 9 9 0 4 2 + band next9 9 9 0 6 3=band next9 9 9 0 0 9:=by
    rw [←MellinOddKKClosedRadialBands.append next9 9 9 0 0 1 1,
      ←MellinOddKKClosedRadialBands.append next9 9 9 0 0 2 2,
      ←MellinOddKKClosedRadialBands.append next9 9 9 0 0 4 2,
      ←MellinOddKKClosedRadialBands.append next9 9 9 0 0 6 3]
  rw [←H,MellinOddKKTwist27Charge9Depth9Band0.measured,
    MellinOddKKTwist27Charge9Depth9Band1.measured,
    MellinOddKKTwist27Charge9Depth9Band2.measured,
    MellinOddKKTwist27Charge9Depth9Band4.measured,
    MellinOddKKTwist27Charge9Depth9Band6.measured]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwist27Charge9Depth9
