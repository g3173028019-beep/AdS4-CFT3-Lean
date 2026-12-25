import AdS4CFT3.MellinOddKKTwist29Charge13Depth7Band0
import AdS4CFT3.MellinOddKKTwist29Charge13Depth7Band1
import AdS4CFT3.MellinOddKKTwist29Charge13Depth7Band2
import AdS4CFT3.MellinOddKKTwist29Charge13Depth7Band4
import AdS4CFT3.MellinOddKKTwist29Charge13Depth7Band6
/-!
# Assemble the complete τ=29, p=13, (q,l)=(7,1) physical residual

Every band is its own already proved contribution. The endpoint
checks only the q+1-term source, absolute Ward head, and rational
sum. None of the certified ancestor traces is evaluated again.
-/
namespace AdS4CFT3.MellinOddKKTwist29Charge13Depth7
open MellinOddKKTwist29SourceGrid (next13 row13)
open MellinOddKKClosedTrialRows (trial)
open MellinOddKKClosedRadialBands (band trial_band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original:trial next13 13 7 1=row13 7:=by
  rw [trial_band]
  have H:band next13 13 7 1 0 1 + band next13 13 7 1 1 1 + band next13 13 7 1 2 2 + band next13 13 7 1 4 2 + band next13 13 7 1 6 1=band next13 13 7 1 0 7:=by
    rw [←MellinOddKKClosedRadialBands.append next13 13 7 1 0 1 1,
      ←MellinOddKKClosedRadialBands.append next13 13 7 1 0 2 2,
      ←MellinOddKKClosedRadialBands.append next13 13 7 1 0 4 2,
      ←MellinOddKKClosedRadialBands.append next13 13 7 1 0 6 1]
  rw [←H,MellinOddKKTwist29Charge13Depth7Band0.measured,
    MellinOddKKTwist29Charge13Depth7Band1.measured,
    MellinOddKKTwist29Charge13Depth7Band2.measured,
    MellinOddKKTwist29Charge13Depth7Band4.measured,
    MellinOddKKTwist29Charge13Depth7Band6.measured]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwist29Charge13Depth7
