import AdS4CFT3.MellinOddKKTwist29NormalizedP3ArchivedConversionBridge
import AdS4CFT3.MellinOddKKNormalizedCandidateBandBridge
/-! Original absolute τ29 radial band, via new independently measured normalized ancestor pieces and the precise historical candidate conversion. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band9
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKTwist29SourceGrid (next3)
open MellinOddKKClosedRadialBands (band)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem normalized_measured : MellinOddKKNormalizedTrialRows.band grid 3 11 2 9 2=6692750770159207534231595113635/1578938106101701979786857148177170038784 := by
  decide +kernel
theorem measured (C:MellinOddKKTwist29NormalizedP3ArchivedConversionBridge.SavedConversion) : band next3 3 11 2 9 2=44172155083050769725928527749991/3979895681595428497973518079343808294682624 := by
  apply MellinOddKKNormalizedCandidateBandBridge.absolute_band next3 grid 3 11 2 9 2 (by norm_num)
  · intro i j hi hj
    apply C
    omega
  · rw [normalized_measured]
    decide +kernel
#print axioms normalized_measured
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band9
