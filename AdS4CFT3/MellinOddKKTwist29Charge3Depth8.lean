import AdS4CFT3.MellinOddKKTwist29Charge3Depth8Band0
import AdS4CFT3.MellinOddKKTwist29Charge3Depth8Band1
import AdS4CFT3.MellinOddKKTwist29Charge3Depth8Band2
import AdS4CFT3.MellinOddKKTwist29Charge3Depth8Band4
import AdS4CFT3.MellinOddKKTwist29Charge3Depth8Band6
import AdS4CFT3.MellinOddKKTwist29NormalizedP3ArchivedConversionBridge
/-! New original τ29 p3 physical residual; normalized arithmetic uses the exact already checked candidate conversion, not a physicality assumption. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth8
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKTwist29SourceGrid (next3 row3)
open MellinOddKKClosedTrialRows (trial)
open MellinOddKKNormalizedTrialRows (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original (C:MellinOddKKTwist29NormalizedP3ArchivedConversionBridge.SavedConversion) : trial next3 3 8 5=row3 8 := by
  change trial next3 3 8 5=next3 8 5
  apply MellinOddKKTwist29NormalizedP3ArchivedConversionBridge.absolute C 8 5 (by decide)
  unfold MellinOddKKNormalizedTrialRows.trial
  have H:band grid 3 8 5 0 1 + band grid 3 8 5 1 1 + band grid 3 8 5 2 2 + band grid 3 8 5 4 2 + band grid 3 8 5 6 2=band grid 3 8 5 0 8:=by
    rw [←MellinOddKKNormalizedTrialRows.band_append grid 3 8 5 0 1 1,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 8 5 0 2 2,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 8 5 0 4 2,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 8 5 0 6 2]
  rw [←H,MellinOddKKTwist29Charge3Depth8Band0.normalized_measured,
    MellinOddKKTwist29Charge3Depth8Band1.normalized_measured,
    MellinOddKKTwist29Charge3Depth8Band2.normalized_measured,
    MellinOddKKTwist29Charge3Depth8Band4.normalized_measured,
    MellinOddKKTwist29Charge3Depth8Band6.normalized_measured]
  decide +kernel
#print axioms original
end AdS4CFT3.MellinOddKKTwist29Charge3Depth8
