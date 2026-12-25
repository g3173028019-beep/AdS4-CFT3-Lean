import AdS4CFT3.MellinOddKKTwist29NormalizedP3ArchivedConversionBridge
/-! New original τ29 p3 physical residual; normalized arithmetic uses the exact already checked candidate conversion, not a physicality assumption. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth0
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKTwist29SourceGrid (next3 row3)
open MellinOddKKClosedTrialRows (trial)
open MellinOddKKNormalizedTrialRows (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original (C:MellinOddKKTwist29NormalizedP3ArchivedConversionBridge.SavedConversion) : trial next3 3 0 13=row3 0 := by
  change trial next3 3 0 13=next3 0 13
  apply MellinOddKKTwist29NormalizedP3ArchivedConversionBridge.absolute C 0 13 (by decide)
  decide +kernel
#print axioms original
end AdS4CFT3.MellinOddKKTwist29Charge3Depth0
