import AdS4CFT3.MellinOddKKTwist29Charge5Depth7Band0
import AdS4CFT3.MellinOddKKTwist29Charge5Depth7Band1
import AdS4CFT3.MellinOddKKTwist29Charge5Depth7Band2
import AdS4CFT3.MellinOddKKTwist29Charge5Depth7Band4
import AdS4CFT3.MellinOddKKTwist29Charge5Depth7Band6
/-!
# Assemble the complete τ=29, p=5, (q,l)=(7,5) physical residual

Every band is its own already proved contribution. The endpoint
checks only the q+1-term source, absolute Ward head, and rational
sum. None of the certified ancestor traces is evaluated again.
-/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth7
open MellinOddKKTwist29SourceGrid (next5 row5)
open MellinOddKKClosedTrialRows (trial)
open MellinOddKKClosedRadialBands (band trial_band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original:trial next5 5 7 5=row5 7:=by
  rw [trial_band]
  have H:band next5 5 7 5 0 1 + band next5 5 7 5 1 1 + band next5 5 7 5 2 2 + band next5 5 7 5 4 2 + band next5 5 7 5 6 1=band next5 5 7 5 0 7:=by
    rw [←MellinOddKKClosedRadialBands.append next5 5 7 5 0 1 1,
      ←MellinOddKKClosedRadialBands.append next5 5 7 5 0 2 2,
      ←MellinOddKKClosedRadialBands.append next5 5 7 5 0 4 2,
      ←MellinOddKKClosedRadialBands.append next5 5 7 5 0 6 1]
  rw [←H,MellinOddKKTwist29Charge5Depth7Band0.measured,
    MellinOddKKTwist29Charge5Depth7Band1.measured,
    MellinOddKKTwist29Charge5Depth7Band2.measured,
    MellinOddKKTwist29Charge5Depth7Band4.measured,
    MellinOddKKTwist29Charge5Depth7Band6.measured]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwist29Charge5Depth7
