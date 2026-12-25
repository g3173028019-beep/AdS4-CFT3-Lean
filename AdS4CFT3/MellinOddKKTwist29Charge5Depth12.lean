import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band0
import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band1
import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band2
import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band4
import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band6
import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band9
/-!
# Assemble the complete τ=29, p=5, (q,l)=(12,0) physical residual

Every band is its own already proved contribution. The endpoint
checks only the q+1-term source, absolute Ward head, and rational
sum. None of the certified ancestor traces is evaluated again.
-/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth12
open MellinOddKKTwist29SourceGrid (next5 row5)
open MellinOddKKClosedTrialRows (trial)
open MellinOddKKClosedRadialBands (band trial_band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original:trial next5 5 12 0=row5 12:=by
  rw [trial_band]
  have H:band next5 5 12 0 0 1 + band next5 5 12 0 1 1 + band next5 5 12 0 2 2 + band next5 5 12 0 4 2 + band next5 5 12 0 6 3 + band next5 5 12 0 9 3=band next5 5 12 0 0 12:=by
    rw [←MellinOddKKClosedRadialBands.append next5 5 12 0 0 1 1,
      ←MellinOddKKClosedRadialBands.append next5 5 12 0 0 2 2,
      ←MellinOddKKClosedRadialBands.append next5 5 12 0 0 4 2,
      ←MellinOddKKClosedRadialBands.append next5 5 12 0 0 6 3,
      ←MellinOddKKClosedRadialBands.append next5 5 12 0 0 9 3]
  rw [←H,MellinOddKKTwist29Charge5Depth12Band0.measured,
    MellinOddKKTwist29Charge5Depth12Band1.measured,
    MellinOddKKTwist29Charge5Depth12Band2.measured,
    MellinOddKKTwist29Charge5Depth12Band4.measured,
    MellinOddKKTwist29Charge5Depth12Band6.measured,
    MellinOddKKTwist29Charge5Depth12Band9.measured]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwist29Charge5Depth12
