import AdS4CFT3.MellinOddKKTwist29NormalizedP3ArchivedConversionBridge
import AdS4CFT3.MellinOddKKNormalizedCandidateBandBridge
/-! Original absolute τ29 radial band, via new independently measured normalized ancestor pieces and the precise historical candidate conversion. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth6Band4
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKTwist29SourceGrid (next3)
open MellinOddKKClosedRadialBands (band)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem normalized_measured : MellinOddKKNormalizedTrialRows.band grid 3 6 7 4 2=55888067579198790369707545/166810871145691355719630061568 := by
  decide +kernel
theorem measured (C:MellinOddKKTwist29NormalizedP3ArchivedConversionBridge.SavedConversion) : band next3 3 6 7 4 2=14586785638170884286493669245/26887290340765001319027827299680149045248 := by
  apply MellinOddKKNormalizedCandidateBandBridge.absolute_band next3 grid 3 6 7 4 2 (by norm_num)
  · intro i j hi hj
    apply C
    omega
  · rw [normalized_measured]
    decide +kernel
#print axioms normalized_measured
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth6Band4
