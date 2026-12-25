import AdS4CFT3.MellinOddKKTwist27Charge3Depth7Band2
import AdS4CFT3.MellinOddKKTwist27NormalizedP3ArchivedConversionBridge
import AdS4CFT3.MellinOddKKTwist27NormalizedP3Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-!
# Assemble the original τ27 p=3 q=7 equation through its normalized residual

Each actual normalized radial strip is certified independently.
Their sum and the exact original normalized source give the
dimensionless Ward residual, then the normalized-grid bridge
recovers the previous unchanged original absolute trial equality.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth7Resumed
open MellinOddKKNormalizedTrialRows (strip band)
open MellinOddKKTwist27SourceGrid (next3 row3)
open MellinOddKKClosedTrialRows (trial)
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
/-- The saved premises are exactly the named source-hash checked CP54 exports; only the new missing strips are imported in this restored environment. -/
theorem original (C : MellinOddKKTwist27NormalizedP3ArchivedConversionBridge.SavedConversion) (saved7B0 : band grid 3 7 5 0 1=1390917126111406687695409597/16393693833676390201659752448000) (saved7B1 : band grid 3 7 5 1 1=14528580531506816352190277743/64919027581358505198572619694080) (saved7B4 : band grid 3 7 5 4 2=15255822023072945065914683/106920366451502684420702208000) (saved7B6 : band grid 3 7 5 6 1=432544485285574493/68456013404139096637440):trial next3 3 7 5=row3 7:=by
  change trial next3 3 7 5=next3 7 5
  apply MellinOddKKTwist27NormalizedP3ArchivedConversionBridge.absolute C 7 5 (by decide)
  unfold MellinOddKKNormalizedTrialRows.trial
  have H:band grid 3 7 5 0 1 + band grid 3 7 5 1 1 + band grid 3 7 5 2 2 + band grid 3 7 5 4 2 + band grid 3 7 5 6 1=band grid 3 7 5 0 7:=by
    rw [←MellinOddKKNormalizedTrialRows.band_append grid 3 7 5 0 1 1,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 7 5 0 2 2,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 7 5 0 4 2,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 7 5 0 6 1]
  rw [←H,saved7B0,
    saved7B1,
    MellinOddKKTwist27Charge3Depth7Band2.measured,
    saved7B4,
    saved7B6]
  decide +kernel
#print axioms original
end AdS4CFT3.MellinOddKKTwist27Charge3Depth7Resumed
