import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band4NormShell4
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band4NormShell5
import AdS4CFT3.MellinOddKKTwist29NormalizedP3ArchivedConversionBridge
import AdS4CFT3.MellinOddKKNormalizedCandidateBandBridge
/-! Original absolute τ29 radial band, via new independently measured normalized ancestor pieces and the precise historical candidate conversion. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band4
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKTwist29SourceGrid (next3)
open MellinOddKKClosedRadialBands (band)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem normalized_measured : MellinOddKKNormalizedTrialRows.band grid 3 11 2 4 2=19949172593181825819421167172037376515/12445126313825713318616135257950722015100928 := by
  simp only [MellinOddKKNormalizedTrialRows.band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKTwist29Charge3Depth11Band4NormShell4.measured,
    MellinOddKKTwist29Charge3Depth11Band4NormShell5.measured] <;> norm_num
theorem measured (C:MellinOddKKTwist29NormalizedP3ArchivedConversionBridge.SavedConversion) : band next3 3 11 2 4 2=11969503555909095491652700303222425909/2851761531828258559611283357570134678257532928 := by
  apply MellinOddKKNormalizedCandidateBandBridge.absolute_band next3 grid 3 11 2 4 2 (by norm_num)
  · intro i j hi hj
    apply C
    omega
  · rw [normalized_measured]
    decide +kernel
#print axioms normalized_measured
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band4
