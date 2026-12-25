import AdS4CFT3.MellinOddKKTwist29Charge3Depth10Band0
import AdS4CFT3.MellinOddKKTwist29Charge3Depth10Band1
import AdS4CFT3.MellinOddKKTwist29Charge3Depth10Band2
import AdS4CFT3.MellinOddKKTwist29Charge3Depth10Band4
import AdS4CFT3.MellinOddKKTwist29Charge3Depth10Band6
import AdS4CFT3.MellinOddKKTwist29Charge3Depth10Band9
import AdS4CFT3.MellinOddKKTwist29NormalizedP3ArchivedConversionBridge
/-! New original τ29 p3 physical residual; normalized arithmetic uses the exact already checked candidate conversion, not a physicality assumption. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth10
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKTwist29SourceGrid (next3 row3)
open MellinOddKKClosedTrialRows (trial)
open MellinOddKKNormalizedTrialRows (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original (C:MellinOddKKTwist29NormalizedP3ArchivedConversionBridge.SavedConversion) : trial next3 3 10 3=row3 10 := by
  change trial next3 3 10 3=next3 10 3
  apply MellinOddKKTwist29NormalizedP3ArchivedConversionBridge.absolute C 10 3 (by decide)
  unfold MellinOddKKNormalizedTrialRows.trial
  have H:band grid 3 10 3 0 1 + band grid 3 10 3 1 1 + band grid 3 10 3 2 2 + band grid 3 10 3 4 2 + band grid 3 10 3 6 3 + band grid 3 10 3 9 1=band grid 3 10 3 0 10:=by
    rw [←MellinOddKKNormalizedTrialRows.band_append grid 3 10 3 0 1 1,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 10 3 0 2 2,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 10 3 0 4 2,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 10 3 0 6 3,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 10 3 0 9 1]
  rw [←H,MellinOddKKTwist29Charge3Depth10Band0.normalized_measured,
    MellinOddKKTwist29Charge3Depth10Band1.normalized_measured,
    MellinOddKKTwist29Charge3Depth10Band2.normalized_measured,
    MellinOddKKTwist29Charge3Depth10Band4.normalized_measured,
    MellinOddKKTwist29Charge3Depth10Band6.normalized_measured,
    MellinOddKKTwist29Charge3Depth10Band9.normalized_measured]
  decide +kernel
#print axioms original
end AdS4CFT3.MellinOddKKTwist29Charge3Depth10
