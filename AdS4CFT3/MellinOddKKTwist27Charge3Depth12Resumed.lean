import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band0
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band1
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band2
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band4
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band6
import AdS4CFT3.MellinOddKKTwist27NormalizedP3ArchivedConversionBridge
import AdS4CFT3.MellinOddKKTwist27NormalizedP3Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-!
# Assemble the original τ27 p=3 q=12 equation through its normalized residual

Each actual normalized radial strip is certified independently.
Their sum and the exact original normalized source give the
dimensionless Ward residual, then the normalized-grid bridge
recovers the previous unchanged original absolute trial equality.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth12Resumed
open MellinOddKKNormalizedTrialRows (strip band)
open MellinOddKKTwist27SourceGrid (next3 row3)
open MellinOddKKClosedTrialRows (trial)
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
/-- The saved premises are exactly the named source-hash checked CP54 exports; only the new missing strips are imported in this restored environment. -/
theorem original (C : MellinOddKKTwist27NormalizedP3ArchivedConversionBridge.SavedConversion) (saved12B9 : band grid 3 12 0 9 3=18271059161912966494768804215751/10058034733544290229457572527796649984000):trial next3 3 12 0=row3 12:=by
  change trial next3 3 12 0=next3 12 0
  apply MellinOddKKTwist27NormalizedP3ArchivedConversionBridge.absolute C 12 0 (by decide)
  unfold MellinOddKKNormalizedTrialRows.trial
  have H:band grid 3 12 0 0 1 + band grid 3 12 0 1 1 + band grid 3 12 0 2 2 + band grid 3 12 0 4 2 + band grid 3 12 0 6 3 + band grid 3 12 0 9 3=band grid 3 12 0 0 12:=by
    rw [←MellinOddKKNormalizedTrialRows.band_append grid 3 12 0 0 1 1,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 12 0 0 2 2,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 12 0 0 4 2,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 12 0 0 6 3,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 12 0 0 9 3]
  rw [←H,MellinOddKKTwist27Charge3Depth12Band0.measured,
    MellinOddKKTwist27Charge3Depth12Band1.measured,
    MellinOddKKTwist27Charge3Depth12Band2.measured,
    MellinOddKKTwist27Charge3Depth12Band4.measured,
    MellinOddKKTwist27Charge3Depth12Band6.measured,
    saved12B9]
  decide +kernel
#print axioms original
end AdS4CFT3.MellinOddKKTwist27Charge3Depth12Resumed
