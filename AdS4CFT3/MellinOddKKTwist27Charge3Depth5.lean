import AdS4CFT3.MellinOddKKTwist27Charge3Depth5Band0
import AdS4CFT3.MellinOddKKTwist27Charge3Depth5Band1
import AdS4CFT3.MellinOddKKTwist27Charge3Depth5Band2
import AdS4CFT3.MellinOddKKTwist27Charge3Depth5Band4
import AdS4CFT3.MellinOddKKTwist27NormalizedP3GridBridge
/-!
# Assemble the original τ27 p=3 q=5 equation through its normalized residual

Each actual normalized radial strip is certified independently.
Their sum and the exact original normalized source give the
dimensionless Ward residual, then the normalized-grid bridge
recovers the previous unchanged original absolute trial equality.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth5
open MellinOddKKTwist27SourceGrid (next3 row3)
open MellinOddKKClosedTrialRows (trial)
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original:trial next3 3 5 7=row3 5:=by
  change trial next3 3 5 7=next3 5 7
  apply MellinOddKKTwist27NormalizedP3GridBridge.absolute 5 7 (by decide)
  unfold MellinOddKKNormalizedTrialRows.trial
  have H:band grid 3 5 7 0 1 + band grid 3 5 7 1 1 + band grid 3 5 7 2 2 + band grid 3 5 7 4 1=band grid 3 5 7 0 5:=by
    rw [←MellinOddKKNormalizedTrialRows.band_append grid 3 5 7 0 1 1,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 5 7 0 2 2,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 5 7 0 4 1]
  rw [←H,MellinOddKKTwist27Charge3Depth5Band0.measured,
    MellinOddKKTwist27Charge3Depth5Band1.measured,
    MellinOddKKTwist27Charge3Depth5Band2.measured,
    MellinOddKKTwist27Charge3Depth5Band4.measured]
  decide +kernel
#print axioms original
end AdS4CFT3.MellinOddKKTwist27Charge3Depth5
