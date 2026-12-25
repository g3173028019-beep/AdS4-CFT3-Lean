import AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band0Resumed
import AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band1
import AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band2
import AdS4CFT3.MellinOddKKTwist27NormalizedP3ArchivedConversionBridge
import AdS4CFT3.MellinOddKKTwist27NormalizedP3Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-!
# Assemble the original τ27 p=3 q=8 equation through its normalized residual

Each actual normalized radial strip is certified independently.
Their sum and the exact original normalized source give the
dimensionless Ward residual, then the normalized-grid bridge
recovers the previous unchanged original absolute trial equality.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth8Resumed
open MellinOddKKNormalizedTrialRows (strip band)
open MellinOddKKTwist27SourceGrid (next3 row3)
open MellinOddKKClosedTrialRows (trial)
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
/-- The saved premises are exactly the named source-hash checked CP54 exports; only the new missing strips are imported in this restored environment. -/
theorem original (C : MellinOddKKTwist27NormalizedP3ArchivedConversionBridge.SavedConversion) (saved8B0K0 : strip grid 3 8 4 0 0 2=-50432304929801505975/27088273838181172903936) (saved8B4 : band grid 3 8 4 4 2=4070992360449561557298376499/77230793474634776577846433284096) (saved8B6 : band grid 3 8 4 6 2=89711034079747889641328809/19801361111039172119746138079232):trial next3 3 8 4=row3 8:=by
  change trial next3 3 8 4=next3 8 4
  apply MellinOddKKTwist27NormalizedP3ArchivedConversionBridge.absolute C 8 4 (by decide)
  unfold MellinOddKKNormalizedTrialRows.trial
  have H:band grid 3 8 4 0 1 + band grid 3 8 4 1 1 + band grid 3 8 4 2 2 + band grid 3 8 4 4 2 + band grid 3 8 4 6 2=band grid 3 8 4 0 8:=by
    rw [←MellinOddKKNormalizedTrialRows.band_append grid 3 8 4 0 1 1,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 8 4 0 2 2,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 8 4 0 4 2,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 8 4 0 6 2]
  rw [←H,(MellinOddKKTwist27Charge3Depth8Band0Resumed.measured saved8B0K0),
    MellinOddKKTwist27Charge3Depth8Band1.measured,
    MellinOddKKTwist27Charge3Depth8Band2.measured,
    saved8B4,
    saved8B6]
  decide +kernel
#print axioms original
end AdS4CFT3.MellinOddKKTwist27Charge3Depth8Resumed
