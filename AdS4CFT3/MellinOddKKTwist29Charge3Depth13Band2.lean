import AdS4CFT3.MellinOddKKTwist29Charge3Depth13Band2NormShell2
import AdS4CFT3.MellinOddKKTwist29Charge3Depth13Band2NormShell3
import AdS4CFT3.MellinOddKKTwist29NormalizedP3ArchivedConversionBridge
import AdS4CFT3.MellinOddKKNormalizedCandidateBandBridge
/-! Original absolute τ29 radial band, via new independently measured normalized ancestor pieces and the precise historical candidate conversion. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth13Band2
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKTwist29SourceGrid (next3)
open MellinOddKKClosedRadialBands (band)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem normalized_measured : MellinOddKKNormalizedTrialRows.band grid 3 13 0 2 2=3712518447070980047372478884789420367455604709/27806985921644270326730069248441457022459967438848000 := by
  simp only [MellinOddKKNormalizedTrialRows.band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKTwist29Charge3Depth13Band2NormShell2.measured,
    MellinOddKKTwist29Charge3Depth13Band2NormShell3.measured] <;> norm_num
theorem measured (C:MellinOddKKTwist29NormalizedP3ArchivedConversionBridge.SavedConversion) : band next3 3 13 0 2 2=3712518447070980047372478884789420367455604709/27806985921644270326730069248441457022459967438848000 := by
  apply MellinOddKKNormalizedCandidateBandBridge.absolute_band next3 grid 3 13 0 2 2 (by norm_num)
  · intro i j hi hj
    apply C
    omega
  · rw [normalized_measured]
    decide +kernel
#print axioms normalized_measured
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth13Band2
