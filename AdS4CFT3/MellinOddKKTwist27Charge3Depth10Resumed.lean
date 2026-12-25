import AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band0
import AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band1
import AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band2
import AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band4
import AdS4CFT3.MellinOddKKTwist27NormalizedP3ArchivedConversionBridge
import AdS4CFT3.MellinOddKKTwist27NormalizedP3Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-!
# Assemble the original τ27 p=3 q=10 equation through its normalized residual

Each actual normalized radial strip is certified independently.
Their sum and the exact original normalized source give the
dimensionless Ward residual, then the normalized-grid bridge
recovers the previous unchanged original absolute trial equality.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth10Resumed
open MellinOddKKNormalizedTrialRows (strip band)
open MellinOddKKTwist27SourceGrid (next3 row3)
open MellinOddKKClosedTrialRows (trial)
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
/-- The saved premises are exactly the named source-hash checked CP54 exports; only the new missing strips are imported in this restored environment. -/
theorem original (C : MellinOddKKTwist27NormalizedP3ArchivedConversionBridge.SavedConversion) (saved10B6 : band grid 3 10 2 6 3=199837957098026288862539352145/210252691851707758559466121284550656) (saved10B9 : band grid 3 10 2 9 1=901808923996359129875/193520117894563227669255684096):trial next3 3 10 2=row3 10:=by
  change trial next3 3 10 2=next3 10 2
  apply MellinOddKKTwist27NormalizedP3ArchivedConversionBridge.absolute C 10 2 (by decide)
  unfold MellinOddKKNormalizedTrialRows.trial
  have H:band grid 3 10 2 0 1 + band grid 3 10 2 1 1 + band grid 3 10 2 2 2 + band grid 3 10 2 4 2 + band grid 3 10 2 6 3 + band grid 3 10 2 9 1=band grid 3 10 2 0 10:=by
    rw [←MellinOddKKNormalizedTrialRows.band_append grid 3 10 2 0 1 1,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 10 2 0 2 2,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 10 2 0 4 2,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 10 2 0 6 3,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 10 2 0 9 1]
  rw [←H,MellinOddKKTwist27Charge3Depth10Band0.measured,
    MellinOddKKTwist27Charge3Depth10Band1.measured,
    MellinOddKKTwist27Charge3Depth10Band2.measured,
    MellinOddKKTwist27Charge3Depth10Band4.measured,
    saved10B6,
    saved10B9]
  decide +kernel
#print axioms original
end AdS4CFT3.MellinOddKKTwist27Charge3Depth10Resumed
