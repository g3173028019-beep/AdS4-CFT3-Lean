import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band0
import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band1
import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band2
import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band4
import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band6
import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band9
/-!
# Assemble the complete τ=29, p=5, (q,l)=(10,2) physical residual

Every band is its own already proved contribution. The endpoint
checks only the q+1-term source, absolute Ward head, and rational
sum. None of the certified ancestor traces is evaluated again.
-/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth10
open MellinOddKKTwist29SourceGrid (next5 row5)
open MellinOddKKClosedTrialRows (trial)
open MellinOddKKClosedRadialBands (band trial_band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original:trial next5 5 10 2=row5 10:=by
  rw [trial_band]
  have H:band next5 5 10 2 0 1 + band next5 5 10 2 1 1 + band next5 5 10 2 2 2 + band next5 5 10 2 4 2 + band next5 5 10 2 6 3 + band next5 5 10 2 9 1=band next5 5 10 2 0 10:=by
    rw [←MellinOddKKClosedRadialBands.append next5 5 10 2 0 1 1,
      ←MellinOddKKClosedRadialBands.append next5 5 10 2 0 2 2,
      ←MellinOddKKClosedRadialBands.append next5 5 10 2 0 4 2,
      ←MellinOddKKClosedRadialBands.append next5 5 10 2 0 6 3,
      ←MellinOddKKClosedRadialBands.append next5 5 10 2 0 9 1]
  rw [←H,MellinOddKKTwist29Charge5Depth10Band0.measured,
    MellinOddKKTwist29Charge5Depth10Band1.measured,
    MellinOddKKTwist29Charge5Depth10Band2.measured,
    MellinOddKKTwist29Charge5Depth10Band4.measured,
    MellinOddKKTwist29Charge5Depth10Band6.measured,
    MellinOddKKTwist29Charge5Depth10Band9.measured]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwist29Charge5Depth10
