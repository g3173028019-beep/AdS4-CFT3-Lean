import AdS4CFT3.MellinOddKKTwist27Charge3Depth9Band0
import AdS4CFT3.MellinOddKKTwist27Charge3Depth9Band1
import AdS4CFT3.MellinOddKKTwist27Charge3Depth9Band2
import AdS4CFT3.MellinOddKKTwist27Charge3Depth9Band4
import AdS4CFT3.MellinOddKKTwist27NormalizedP3ArchivedConversionBridge
import AdS4CFT3.MellinOddKKTwist27NormalizedP3Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-!
# Assemble the original τ27 p=3 q=9 equation through its normalized residual

Each actual normalized radial strip is certified independently.
Their sum and the exact original normalized source give the
dimensionless Ward residual, then the normalized-grid bridge
recovers the previous unchanged original absolute trial equality.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth9Resumed
open MellinOddKKNormalizedTrialRows (strip band)
open MellinOddKKTwist27SourceGrid (next3 row3)
open MellinOddKKClosedTrialRows (trial)
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
/-- The saved premises are exactly the named source-hash checked CP54 exports; only the new missing strips are imported in this restored environment. -/
theorem original (C : MellinOddKKTwist27NormalizedP3ArchivedConversionBridge.SavedConversion) (saved9B6 : band grid 3 9 3 6 3=64501750121112062394333297023/28089417504226859385949384731525120):trial next3 3 9 3=row3 9:=by
  change trial next3 3 9 3=next3 9 3
  apply MellinOddKKTwist27NormalizedP3ArchivedConversionBridge.absolute C 9 3 (by decide)
  unfold MellinOddKKNormalizedTrialRows.trial
  have H:band grid 3 9 3 0 1 + band grid 3 9 3 1 1 + band grid 3 9 3 2 2 + band grid 3 9 3 4 2 + band grid 3 9 3 6 3=band grid 3 9 3 0 9:=by
    rw [←MellinOddKKNormalizedTrialRows.band_append grid 3 9 3 0 1 1,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 9 3 0 2 2,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 9 3 0 4 2,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 9 3 0 6 3]
  rw [←H,MellinOddKKTwist27Charge3Depth9Band0.measured,
    MellinOddKKTwist27Charge3Depth9Band1.measured,
    MellinOddKKTwist27Charge3Depth9Band2.measured,
    MellinOddKKTwist27Charge3Depth9Band4.measured,
    saved9B6]
  decide +kernel
#print axioms original
end AdS4CFT3.MellinOddKKTwist27Charge3Depth9Resumed
