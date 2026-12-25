import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band0
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band1
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band2
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band4
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band6
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band9
import AdS4CFT3.MellinOddKKTwist29NormalizedP3ArchivedConversionBridge
/-! New original τ29 p3 physical residual; normalized arithmetic uses the exact already checked candidate conversion, not a physicality assumption. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth11
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKTwist29SourceGrid (next3 row3)
open MellinOddKKClosedTrialRows (trial)
open MellinOddKKNormalizedTrialRows (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original (C:MellinOddKKTwist29NormalizedP3ArchivedConversionBridge.SavedConversion) : trial next3 3 11 2=row3 11 := by
  change trial next3 3 11 2=next3 11 2
  apply MellinOddKKTwist29NormalizedP3ArchivedConversionBridge.absolute C 11 2 (by decide)
  unfold MellinOddKKNormalizedTrialRows.trial
  have H:band grid 3 11 2 0 1 + band grid 3 11 2 1 1 + band grid 3 11 2 2 2 + band grid 3 11 2 4 2 + band grid 3 11 2 6 3 + band grid 3 11 2 9 2=band grid 3 11 2 0 11:=by
    rw [←MellinOddKKNormalizedTrialRows.band_append grid 3 11 2 0 1 1,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 11 2 0 2 2,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 11 2 0 4 2,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 11 2 0 6 3,
      ←MellinOddKKNormalizedTrialRows.band_append grid 3 11 2 0 9 2]
  rw [←H,MellinOddKKTwist29Charge3Depth11Band0.normalized_measured,
    MellinOddKKTwist29Charge3Depth11Band1.normalized_measured,
    MellinOddKKTwist29Charge3Depth11Band2.normalized_measured,
    MellinOddKKTwist29Charge3Depth11Band4.normalized_measured,
    MellinOddKKTwist29Charge3Depth11Band6.normalized_measured,
    MellinOddKKTwist29Charge3Depth11Band9.normalized_measured]
  decide +kernel
#print axioms original
end AdS4CFT3.MellinOddKKTwist29Charge3Depth11
