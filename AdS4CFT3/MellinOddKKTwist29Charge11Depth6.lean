import AdS4CFT3.MellinOddKKTwist29Charge11Depth6Band0
import AdS4CFT3.MellinOddKKTwist29Charge11Depth6Band1
import AdS4CFT3.MellinOddKKTwist29Charge11Depth6Band2
import AdS4CFT3.MellinOddKKTwist29Charge11Depth6Band4
/-!
# Assemble the complete τ=29, p=11, (q,l)=(6,3) physical residual

Every band is its own already proved contribution. The endpoint
checks only the q+1-term source, absolute Ward head, and rational
sum. None of the certified ancestor traces is evaluated again.
-/
namespace AdS4CFT3.MellinOddKKTwist29Charge11Depth6
open MellinOddKKTwist29SourceGrid (next11 row11)
open MellinOddKKClosedTrialRows (trial)
open MellinOddKKClosedRadialBands (band trial_band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original:trial next11 11 6 3=row11 6:=by
  rw [trial_band]
  have H:band next11 11 6 3 0 1 + band next11 11 6 3 1 1 + band next11 11 6 3 2 2 + band next11 11 6 3 4 2=band next11 11 6 3 0 6:=by
    rw [←MellinOddKKClosedRadialBands.append next11 11 6 3 0 1 1,
      ←MellinOddKKClosedRadialBands.append next11 11 6 3 0 2 2,
      ←MellinOddKKClosedRadialBands.append next11 11 6 3 0 4 2]
  rw [←H,MellinOddKKTwist29Charge11Depth6Band0.measured,
    MellinOddKKTwist29Charge11Depth6Band1.measured,
    MellinOddKKTwist29Charge11Depth6Band2.measured,
    MellinOddKKTwist29Charge11Depth6Band4.measured]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwist29Charge11Depth6
