import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band2NormShell2
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band2NormShell3
import AdS4CFT3.MellinOddKKTwist29NormalizedP3ArchivedConversionBridge
import AdS4CFT3.MellinOddKKNormalizedCandidateBandBridge
/-! Original absolute τ29 radial band, via new independently measured normalized ancestor pieces and the precise historical candidate conversion. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band2
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKTwist29SourceGrid (next3)
open MellinOddKKClosedRadialBands (band)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem normalized_measured : MellinOddKKNormalizedTrialRows.band grid 3 11 2 2 2=20107121079319252575658190690138895996775/8036687119897153261148306139762389801276276736 := by
  simp only [MellinOddKKNormalizedTrialRows.band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKTwist29Charge3Depth11Band2NormShell2.measured,
    MellinOddKKTwist29Charge3Depth11Band2NormShell3.measured] <;> norm_num
theorem measured (C:MellinOddKKTwist29NormalizedP3ArchivedConversionBridge.SavedConversion) : band next3 3 11 2 2 2=4021424215863850515131638138027779199355/613860521083426382427290665705673634051797286912 := by
  apply MellinOddKKNormalizedCandidateBandBridge.absolute_band next3 grid 3 11 2 2 2 (by norm_num)
  · intro i j hi hj
    apply C
    omega
  · rw [normalized_measured]
    decide +kernel
#print axioms normalized_measured
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band2
