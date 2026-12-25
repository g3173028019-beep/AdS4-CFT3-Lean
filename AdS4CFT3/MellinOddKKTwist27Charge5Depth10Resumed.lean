import AdS4CFT3.MellinOddKKTwist27Charge5Depth10Band0
import AdS4CFT3.MellinOddKKTwist27Charge5Depth10Band1
import AdS4CFT3.MellinOddKKTwist27Charge5Depth10Band2
import AdS4CFT3.MellinOddKKTwist27Charge5Depth10Band4
import AdS4CFT3.MellinOddKKPrunedShellPhysicalTrial
import AdS4CFT3.MellinOddKKTwist27SourceGrid
/-!
# Assemble the complete τ=27, p=5, (q,l)=(10,1) physical residual

Every band is its own already proved contribution. The endpoint
checks only the q+1-term source, absolute Ward head, and rational
sum. None of the certified ancestor traces is evaluated again.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge5Depth10Resumed
open MellinOddKKClosedTrialRows (strip)
open MellinOddKKClosedRadialBands (band)
open MellinOddKKTwist27SourceGrid (next5 row5)
open MellinOddKKClosedTrialRows (trial)
open MellinOddKKClosedRadialBands (band trial_band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
/-- The saved premises are exactly the named source-hash checked CP54 exports; only the new missing strips are imported in this restored environment. -/
theorem original (saved10B6 : band next5 5 10 1 6 3=505482172429207173845392634905979/1542049113385112567672503972050606489600) (saved10B9 : band next5 5 10 1 9 1=1920929880213996130721/995436503866655752082318950400):trial next5 5 10 1=row5 10:=by
  rw [trial_band]
  have H:band next5 5 10 1 0 1 + band next5 5 10 1 1 1 + band next5 5 10 1 2 2 + band next5 5 10 1 4 2 + band next5 5 10 1 6 3 + band next5 5 10 1 9 1=band next5 5 10 1 0 10:=by
    rw [←MellinOddKKClosedRadialBands.append next5 5 10 1 0 1 1,
      ←MellinOddKKClosedRadialBands.append next5 5 10 1 0 2 2,
      ←MellinOddKKClosedRadialBands.append next5 5 10 1 0 4 2,
      ←MellinOddKKClosedRadialBands.append next5 5 10 1 0 6 3,
      ←MellinOddKKClosedRadialBands.append next5 5 10 1 0 9 1]
  rw [←H,MellinOddKKTwist27Charge5Depth10Band0.measured,
    MellinOddKKTwist27Charge5Depth10Band1.measured,
    MellinOddKKTwist27Charge5Depth10Band2.measured,
    MellinOddKKTwist27Charge5Depth10Band4.measured,
    saved10B6,
    saved10B9]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwist27Charge5Depth10Resumed
