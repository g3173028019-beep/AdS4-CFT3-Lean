import AdS4CFT3.MellinOddKKTwist29Charge5Depth8Band0
import AdS4CFT3.MellinOddKKTwist29Charge5Depth8Band1
import AdS4CFT3.MellinOddKKTwist29Charge5Depth8Band2
import AdS4CFT3.MellinOddKKTwist29Charge5Depth8Band4
import AdS4CFT3.MellinOddKKTwist29Charge5Depth8Band6
/-!
# Assemble the complete τ=29, p=5, (q,l)=(8,4) physical residual

Every band is its own already proved contribution. The endpoint
checks only the q+1-term source, absolute Ward head, and rational
sum. None of the certified ancestor traces is evaluated again.
-/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth8
open MellinOddKKTwist29SourceGrid (next5 row5)
open MellinOddKKClosedTrialRows (trial)
open MellinOddKKClosedRadialBands (band trial_band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original:trial next5 5 8 4=row5 8:=by
  rw [trial_band]
  have H:band next5 5 8 4 0 1 + band next5 5 8 4 1 1 + band next5 5 8 4 2 2 + band next5 5 8 4 4 2 + band next5 5 8 4 6 2=band next5 5 8 4 0 8:=by
    rw [←MellinOddKKClosedRadialBands.append next5 5 8 4 0 1 1,
      ←MellinOddKKClosedRadialBands.append next5 5 8 4 0 2 2,
      ←MellinOddKKClosedRadialBands.append next5 5 8 4 0 4 2,
      ←MellinOddKKClosedRadialBands.append next5 5 8 4 0 6 2]
  rw [←H,MellinOddKKTwist29Charge5Depth8Band0.measured,
    MellinOddKKTwist29Charge5Depth8Band1.measured,
    MellinOddKKTwist29Charge5Depth8Band2.measured,
    MellinOddKKTwist29Charge5Depth8Band4.measured,
    MellinOddKKTwist29Charge5Depth8Band6.measured]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwist29Charge5Depth8
