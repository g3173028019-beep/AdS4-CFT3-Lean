import AdS4CFT3.MellinOddKKTwist29Charge3Depth9Band0
import AdS4CFT3.MellinOddKKTwist29Charge3Depth9Band1
import AdS4CFT3.MellinOddKKTwist29Charge3Depth9Band2
import AdS4CFT3.MellinOddKKTwist29Charge3Depth9Band4
import AdS4CFT3.MellinOddKKTwist29Charge3Depth9Band6
import AdS4CFT3.MellinOddKKTwist29NormalizedP3ArchivedConversionBridge
/-! New original τ29 p3 physical residual; normalized arithmetic uses the exact already checked candidate conversion, not a physicality assumption. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth9
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKTwist29SourceGrid (next3 row3)
open MellinOddKKClosedTrialRows (trial)
open MellinOddKKNormalizedTrialRows (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original (C:MellinOddKKTwist29NormalizedP3ArchivedConversionBridge.SavedConversion) : trial next3 3 9 4=row3 9 := by
  change trial next3 3 9 4=next3 9 4
  apply MellinOddKKTwist29NormalizedP3ArchivedConversionBridge.absolute C 9 4 (by decide)
  unfold MellinOddKKNormalizedTrialRows.trial
  have H:band grid 3 9 4 0 1 + band grid 3 9 4 1 1 + band grid 3 9 4 2 2 + band grid 3 9 4 4 2 + band grid 3 9 4 6 3=band grid 3 9 4 0 9:=by
    rw [←MellinOddKKNormalizedTrialRows.band_append grid 3 9 4 0 1 1,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 9 4 0 2 2,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 9 4 0 4 2,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 9 4 0 6 3]
  rw [←H,MellinOddKKTwist29Charge3Depth9Band0.normalized_measured,
    MellinOddKKTwist29Charge3Depth9Band1.normalized_measured,
    MellinOddKKTwist29Charge3Depth9Band2.normalized_measured,
    MellinOddKKTwist29Charge3Depth9Band4.normalized_measured,
    MellinOddKKTwist29Charge3Depth9Band6.normalized_measured]
  decide +kernel
#print axioms original
end AdS4CFT3.MellinOddKKTwist29Charge3Depth9
