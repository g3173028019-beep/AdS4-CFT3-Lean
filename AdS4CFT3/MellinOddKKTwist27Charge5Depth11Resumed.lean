import AdS4CFT3.MellinOddKKTwist27Charge5Depth11Band0
import AdS4CFT3.MellinOddKKTwist27Charge5Depth11Band1
import AdS4CFT3.MellinOddKKTwist27Charge5Depth11Band2
import AdS4CFT3.MellinOddKKTwist27Charge5Depth11Band4
import AdS4CFT3.MellinOddKKTwist27Charge5Depth11Band6
import AdS4CFT3.MellinOddKKPrunedShellPhysicalTrial
import AdS4CFT3.MellinOddKKTwist27SourceGrid
/-!
# Assemble the complete τ=27, p=5, (q,l)=(11,0) physical residual

Every band is its own already proved contribution. The endpoint
checks only the q+1-term source, absolute Ward head, and rational
sum. None of the certified ancestor traces is evaluated again.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge5Depth11Resumed
open MellinOddKKClosedTrialRows (strip)
open MellinOddKKClosedRadialBands (band)
open MellinOddKKTwist27SourceGrid (next5 row5)
open MellinOddKKClosedTrialRows (trial)
open MellinOddKKClosedRadialBands (band trial_band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
/-- The saved premises are exactly the named source-hash checked CP54 exports; only the new missing strips are imported in this restored environment. -/
theorem original (saved11B9 : band next5 5 11 0 9 2=194395760080071028819425648289/6518023660850994532338576666918912000):trial next5 5 11 0=row5 11:=by
  rw [trial_band]
  have H:band next5 5 11 0 0 1 + band next5 5 11 0 1 1 + band next5 5 11 0 2 2 + band next5 5 11 0 4 2 + band next5 5 11 0 6 3 + band next5 5 11 0 9 2=band next5 5 11 0 0 11:=by
    rw [←MellinOddKKClosedRadialBands.append next5 5 11 0 0 1 1,
      ←MellinOddKKClosedRadialBands.append next5 5 11 0 0 2 2,
      ←MellinOddKKClosedRadialBands.append next5 5 11 0 0 4 2,
      ←MellinOddKKClosedRadialBands.append next5 5 11 0 0 6 3,
      ←MellinOddKKClosedRadialBands.append next5 5 11 0 0 9 2]
  rw [←H,MellinOddKKTwist27Charge5Depth11Band0.measured,
    MellinOddKKTwist27Charge5Depth11Band1.measured,
    MellinOddKKTwist27Charge5Depth11Band2.measured,
    MellinOddKKTwist27Charge5Depth11Band4.measured,
    MellinOddKKTwist27Charge5Depth11Band6.measured,
    saved11B9]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwist27Charge5Depth11Resumed
