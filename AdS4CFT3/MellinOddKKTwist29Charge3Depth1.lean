import AdS4CFT3.MellinOddKKTwist29NormalizedP3ArchivedConversionBridge
/-! New original τ29 p3 physical residual; normalized arithmetic uses the exact already checked candidate conversion, not a physicality assumption. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth1
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKTwist29SourceGrid (next3 row3)
open MellinOddKKClosedTrialRows (trial)
open MellinOddKKNormalizedTrialRows (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original (C:MellinOddKKTwist29NormalizedP3ArchivedConversionBridge.SavedConversion) : trial next3 3 1 12=row3 1 := by
  change trial next3 3 1 12=next3 1 12
  apply MellinOddKKTwist29NormalizedP3ArchivedConversionBridge.absolute C 1 12 (by decide)
  decide +kernel
#print axioms original
end AdS4CFT3.MellinOddKKTwist29Charge3Depth1
