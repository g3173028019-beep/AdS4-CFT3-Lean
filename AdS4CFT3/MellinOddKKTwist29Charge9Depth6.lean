import AdS4CFT3.MellinOddKKTwist29Charge9Depth6Band0
import AdS4CFT3.MellinOddKKTwist29Charge9Depth6Band1
import AdS4CFT3.MellinOddKKTwist29Charge9Depth6Band2
import AdS4CFT3.MellinOddKKTwist29Charge9Depth6Band4
/-!
# Assemble the complete τ=29, p=9, (q,l)=(6,4) physical residual

Every band is its own already proved contribution. The endpoint
checks only the q+1-term source, absolute Ward head, and rational
sum. None of the certified ancestor traces is evaluated again.
-/
namespace AdS4CFT3.MellinOddKKTwist29Charge9Depth6
open MellinOddKKTwist29SourceGrid (next9 row9)
open MellinOddKKClosedTrialRows (trial)
open MellinOddKKClosedRadialBands (band trial_band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original:trial next9 9 6 4=row9 6:=by
  rw [trial_band]
  have H:band next9 9 6 4 0 1 + band next9 9 6 4 1 1 + band next9 9 6 4 2 2 + band next9 9 6 4 4 2=band next9 9 6 4 0 6:=by
    rw [←MellinOddKKClosedRadialBands.append next9 9 6 4 0 1 1,
      ←MellinOddKKClosedRadialBands.append next9 9 6 4 0 2 2,
      ←MellinOddKKClosedRadialBands.append next9 9 6 4 0 4 2]
  rw [←H,MellinOddKKTwist29Charge9Depth6Band0.measured,
    MellinOddKKTwist29Charge9Depth6Band1.measured,
    MellinOddKKTwist29Charge9Depth6Band2.measured,
    MellinOddKKTwist29Charge9Depth6Band4.measured]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwist29Charge9Depth6
