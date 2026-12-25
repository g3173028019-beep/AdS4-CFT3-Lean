import AdS4CFT3.MellinOddKKTwist29Charge15Depth6Band0
import AdS4CFT3.MellinOddKKTwist29Charge15Depth6Band1
import AdS4CFT3.MellinOddKKTwist29Charge15Depth6Band2
import AdS4CFT3.MellinOddKKTwist29Charge15Depth6Band4
/-!
# Assemble the complete τ=29, p=15, (q,l)=(6,1) physical residual

Every band is its own already proved contribution. The endpoint
checks only the q+1-term source, absolute Ward head, and rational
sum. None of the certified ancestor traces is evaluated again.
-/
namespace AdS4CFT3.MellinOddKKTwist29Charge15Depth6
open MellinOddKKTwist29SourceGrid (next15 row15)
open MellinOddKKClosedTrialRows (trial)
open MellinOddKKClosedRadialBands (band trial_band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original:trial next15 15 6 1=row15 6:=by
  rw [trial_band]
  have H:band next15 15 6 1 0 1 + band next15 15 6 1 1 1 + band next15 15 6 1 2 2 + band next15 15 6 1 4 2=band next15 15 6 1 0 6:=by
    rw [←MellinOddKKClosedRadialBands.append next15 15 6 1 0 1 1,
      ←MellinOddKKClosedRadialBands.append next15 15 6 1 0 2 2,
      ←MellinOddKKClosedRadialBands.append next15 15 6 1 0 4 2]
  rw [←H,MellinOddKKTwist29Charge15Depth6Band0.measured,
    MellinOddKKTwist29Charge15Depth6Band1.measured,
    MellinOddKKTwist29Charge15Depth6Band2.measured,
    MellinOddKKTwist29Charge15Depth6Band4.measured]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwist29Charge15Depth6
