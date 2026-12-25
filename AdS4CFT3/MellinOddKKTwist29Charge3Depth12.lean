import AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band0
import AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band1
import AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band2
import AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band4
import AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band6
import AdS4CFT3.MellinOddKKTwist29Charge3Depth12Band9
import AdS4CFT3.MellinOddKKTwist29NormalizedP3ArchivedConversionBridge
/-! New original τ29 p3 physical residual; normalized arithmetic uses the exact already checked candidate conversion, not a physicality assumption. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth12
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKTwist29SourceGrid (next3 row3)
open MellinOddKKClosedTrialRows (trial)
open MellinOddKKNormalizedTrialRows (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original (C:MellinOddKKTwist29NormalizedP3ArchivedConversionBridge.SavedConversion) : trial next3 3 12 1=row3 12 := by
  change trial next3 3 12 1=next3 12 1
  apply MellinOddKKTwist29NormalizedP3ArchivedConversionBridge.absolute C 12 1 (by decide)
  unfold MellinOddKKNormalizedTrialRows.trial
  have H:band grid 3 12 1 0 1 + band grid 3 12 1 1 1 + band grid 3 12 1 2 2 + band grid 3 12 1 4 2 + band grid 3 12 1 6 3 + band grid 3 12 1 9 3=band grid 3 12 1 0 12:=by
    rw [←MellinOddKKNormalizedTrialRows.band_append grid 3 12 1 0 1 1,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 12 1 0 2 2,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 12 1 0 4 2,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 12 1 0 6 3,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 12 1 0 9 3]
  rw [←H,MellinOddKKTwist29Charge3Depth12Band0.normalized_measured,
    MellinOddKKTwist29Charge3Depth12Band1.normalized_measured,
    MellinOddKKTwist29Charge3Depth12Band2.normalized_measured,
    MellinOddKKTwist29Charge3Depth12Band4.normalized_measured,
    MellinOddKKTwist29Charge3Depth12Band6.normalized_measured,
    MellinOddKKTwist29Charge3Depth12Band9.normalized_measured]
  decide +kernel
#print axioms original
end AdS4CFT3.MellinOddKKTwist29Charge3Depth12
