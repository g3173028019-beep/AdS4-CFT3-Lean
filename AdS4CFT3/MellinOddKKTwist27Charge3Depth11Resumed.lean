import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band0
import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band1
import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band2
import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band4
import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band6
import AdS4CFT3.MellinOddKKTwist27NormalizedP3ArchivedConversionBridge
import AdS4CFT3.MellinOddKKTwist27NormalizedP3Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-!
# Assemble the original τ27 p=3 q=11 equation through its normalized residual

Each actual normalized radial strip is certified independently.
Their sum and the exact original normalized source give the
dimensionless Ward residual, then the normalized-grid bridge
recovers the previous unchanged original absolute trial equality.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth11Resumed
open MellinOddKKNormalizedTrialRows (strip band)
open MellinOddKKTwist27SourceGrid (next3 row3)
open MellinOddKKClosedTrialRows (trial)
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
/-- The saved premises are exactly the named source-hash checked CP54 exports; only the new missing strips are imported in this restored environment. -/
theorem original (C : MellinOddKKTwist27NormalizedP3ArchivedConversionBridge.SavedConversion) (saved11B9 : band grid 3 11 1 9 2=3168253310057335749702130843/854536881288826039022315068037529600):trial next3 3 11 1=row3 11:=by
  change trial next3 3 11 1=next3 11 1
  apply MellinOddKKTwist27NormalizedP3ArchivedConversionBridge.absolute C 11 1 (by decide)
  unfold MellinOddKKNormalizedTrialRows.trial
  have H:band grid 3 11 1 0 1 + band grid 3 11 1 1 1 + band grid 3 11 1 2 2 + band grid 3 11 1 4 2 + band grid 3 11 1 6 3 + band grid 3 11 1 9 2=band grid 3 11 1 0 11:=by
    rw [←MellinOddKKNormalizedTrialRows.band_append grid 3 11 1 0 1 1,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 11 1 0 2 2,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 11 1 0 4 2,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 11 1 0 6 3,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 11 1 0 9 2]
  rw [←H,MellinOddKKTwist27Charge3Depth11Band0.measured,
    MellinOddKKTwist27Charge3Depth11Band1.measured,
    MellinOddKKTwist27Charge3Depth11Band2.measured,
    MellinOddKKTwist27Charge3Depth11Band4.measured,
    MellinOddKKTwist27Charge3Depth11Band6.measured,
    saved11B9]
  decide +kernel
#print axioms original
end AdS4CFT3.MellinOddKKTwist27Charge3Depth11Resumed
