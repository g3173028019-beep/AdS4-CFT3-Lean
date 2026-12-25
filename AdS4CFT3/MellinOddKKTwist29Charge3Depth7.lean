import AdS4CFT3.MellinOddKKTwist29Charge3Depth7Band0
import AdS4CFT3.MellinOddKKTwist29Charge3Depth7Band1
import AdS4CFT3.MellinOddKKTwist29Charge3Depth7Band2
import AdS4CFT3.MellinOddKKTwist29Charge3Depth7Band4
import AdS4CFT3.MellinOddKKTwist29Charge3Depth7Band6
import AdS4CFT3.MellinOddKKTwist29NormalizedP3ArchivedConversionBridge
/-! New original τ29 p3 physical residual; normalized arithmetic uses the exact already checked candidate conversion, not a physicality assumption. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth7
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKTwist29SourceGrid (next3 row3)
open MellinOddKKClosedTrialRows (trial)
open MellinOddKKNormalizedTrialRows (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original (C:MellinOddKKTwist29NormalizedP3ArchivedConversionBridge.SavedConversion) : trial next3 3 7 6=row3 7 := by
  change trial next3 3 7 6=next3 7 6
  apply MellinOddKKTwist29NormalizedP3ArchivedConversionBridge.absolute C 7 6 (by decide)
  unfold MellinOddKKNormalizedTrialRows.trial
  have H:band grid 3 7 6 0 1 + band grid 3 7 6 1 1 + band grid 3 7 6 2 2 + band grid 3 7 6 4 2 + band grid 3 7 6 6 1=band grid 3 7 6 0 7:=by
    rw [←MellinOddKKNormalizedTrialRows.band_append grid 3 7 6 0 1 1,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 7 6 0 2 2,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 7 6 0 4 2,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 7 6 0 6 1]
  rw [←H,MellinOddKKTwist29Charge3Depth7Band0.normalized_measured,
    MellinOddKKTwist29Charge3Depth7Band1.normalized_measured,
    MellinOddKKTwist29Charge3Depth7Band2.normalized_measured,
    MellinOddKKTwist29Charge3Depth7Band4.normalized_measured,
    MellinOddKKTwist29Charge3Depth7Band6.normalized_measured]
  decide +kernel
#print axioms original
end AdS4CFT3.MellinOddKKTwist29Charge3Depth7
