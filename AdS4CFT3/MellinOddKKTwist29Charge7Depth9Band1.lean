import AdS4CFT3.MellinOddKKTwist29Charge7Depth9Band1NormSpin0
import AdS4CFT3.MellinOddKKTwist29Charge7Depth9Band1NormSpin2
import AdS4CFT3.MellinOddKKTwist29Charge7Depth9Band1NormSpin4
import AdS4CFT3.MellinOddKKTwist29Charge7Depth9Band1NormSpin5
import AdS4CFT3.MellinOddKKTwist29Charge7Depth9Band1NormSpin6
import AdS4CFT3.MellinOddKKTwist29Charge7Depth9Band1NormSpin7
import AdS4CFT3.MellinOddKKTwist29Charge7Depth9Band1NormSpin8
import AdS4CFT3.MellinOddKKTwist29NormalizedP7GridConversion
/-! New original pending absolute τ29 band, independently checked
in its original normalized coordinates and transported back by the
exact candidate conversion. The absolute trace theorem is unchanged. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge7Depth9Band1
open MellinOddKKTwist29SourceGrid (next7)
open MellinOddKKTwist29NormalizedP7Grid (grid)
open MellinOddKKClosedRadialBands (band)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem normalized_measured : MellinOddKKNormalizedTrialRows.band grid 7 9 2 1 1=41018848233767955298903570272223911981/317461533047109869484814639093275969978368 := by
  simp only [MellinOddKKNormalizedTrialRows.band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 7 9 2 1 0 2 7,
    MellinOddKKNormalizedTrialRows.strip_append grid 7 9 2 1 2 2 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 7 9 2 1 4 1 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 7 9 2 1 5 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 7 9 2 1 6 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 7 9 2 1 7 1 1]
  rw [MellinOddKKTwist29Charge7Depth9Band1NormSpin0.measured,
    MellinOddKKTwist29Charge7Depth9Band1NormSpin2.measured,
    MellinOddKKTwist29Charge7Depth9Band1NormSpin4.measured,
    MellinOddKKTwist29Charge7Depth9Band1NormSpin5.measured,
    MellinOddKKTwist29Charge7Depth9Band1NormSpin6.measured,
    MellinOddKKTwist29Charge7Depth9Band1NormSpin7.measured,
    MellinOddKKTwist29Charge7Depth9Band1NormSpin8.measured] <;> norm_num
theorem measured:band next7 7 9 2 1 1=22788249018759975166057539040124395545/59907903417699607916864535299596272225222656:=by
  apply MellinOddKKNormalizedCandidateBandBridge.absolute_band next7 grid 7 9 2 1 1 (by norm_num)
  · intro i j hi hj
    apply MellinOddKKTwist29NormalizedP7GridConversion.conversion
    omega
  · rw [normalized_measured]
    decide +kernel
#print axioms normalized_measured
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge7Depth9Band1
