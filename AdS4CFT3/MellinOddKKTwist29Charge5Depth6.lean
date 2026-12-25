import AdS4CFT3.MellinOddKKTwist29Charge5Depth6Band0
import AdS4CFT3.MellinOddKKTwist29Charge5Depth6Band1
import AdS4CFT3.MellinOddKKTwist29Charge5Depth6Band2
import AdS4CFT3.MellinOddKKTwist29Charge5Depth6Band4
/-!
# Assemble the complete τ=29, p=5, (q,l)=(6,6) physical residual

Every band is its own already proved contribution. The endpoint
checks only the q+1-term source, absolute Ward head, and rational
sum. None of the certified ancestor traces is evaluated again.
-/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth6
open MellinOddKKTwist29SourceGrid (next5 row5)
open MellinOddKKClosedTrialRows (trial)
open MellinOddKKClosedRadialBands (band trial_band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original:trial next5 5 6 6=row5 6:=by
  rw [trial_band]
  have H:band next5 5 6 6 0 1 + band next5 5 6 6 1 1 + band next5 5 6 6 2 2 + band next5 5 6 6 4 2=band next5 5 6 6 0 6:=by
    rw [←MellinOddKKClosedRadialBands.append next5 5 6 6 0 1 1,
      ←MellinOddKKClosedRadialBands.append next5 5 6 6 0 2 2,
      ←MellinOddKKClosedRadialBands.append next5 5 6 6 0 4 2]
  rw [←H,MellinOddKKTwist29Charge5Depth6Band0.measured,
    MellinOddKKTwist29Charge5Depth6Band1.measured,
    MellinOddKKTwist29Charge5Depth6Band2.measured,
    MellinOddKKTwist29Charge5Depth6Band4.measured]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwist29Charge5Depth6
