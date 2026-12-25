import AdS4CFT3.MellinOddKKTwist29Charge7Depth10Band0NormSpin0
import AdS4CFT3.MellinOddKKTwist29Charge7Depth10Band0NormSpin2
import AdS4CFT3.MellinOddKKTwist29Charge7Depth10Band0NormSpin4
import AdS4CFT3.MellinOddKKTwist29Charge7Depth10Band0NormSpin5
import AdS4CFT3.MellinOddKKTwist29Charge7Depth10Band0NormSpin6
import AdS4CFT3.MellinOddKKTwist29Charge7Depth10Band0NormSpin7
import AdS4CFT3.MellinOddKKTwist29Charge7Depth10Band0NormSpin8
import AdS4CFT3.MellinOddKKTwist29Charge7Depth10Band0NormSpin9
import AdS4CFT3.MellinOddKKTwist29Charge7Depth10Band0NormSpin10
import AdS4CFT3.MellinOddKKTwist29NormalizedP7GridConversion
/-! New original pending absolute τ29 band, independently checked
in its original normalized coordinates and transported back by the
exact candidate conversion. The absolute trace theorem is unchanged. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge7Depth10Band0
open MellinOddKKTwist29SourceGrid (next7)
open MellinOddKKTwist29NormalizedP7Grid (grid)
open MellinOddKKClosedRadialBands (band)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem normalized_measured : MellinOddKKNormalizedTrialRows.band grid 7 10 1 0 1=3906365907775833532327609189227221593/506069656273796957630241929344040231239680 := by
  simp only [MellinOddKKNormalizedTrialRows.band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 7 10 1 0 0 2 9,
    MellinOddKKNormalizedTrialRows.strip_append grid 7 10 1 0 2 2 7,
    MellinOddKKNormalizedTrialRows.strip_append grid 7 10 1 0 4 1 6,
    MellinOddKKNormalizedTrialRows.strip_append grid 7 10 1 0 5 1 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 7 10 1 0 6 1 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 7 10 1 0 7 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 7 10 1 0 8 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 7 10 1 0 9 1 1]
  rw [MellinOddKKTwist29Charge7Depth10Band0NormSpin0.measured,
    MellinOddKKTwist29Charge7Depth10Band0NormSpin2.measured,
    MellinOddKKTwist29Charge7Depth10Band0NormSpin4.measured,
    MellinOddKKTwist29Charge7Depth10Band0NormSpin5.measured,
    MellinOddKKTwist29Charge7Depth10Band0NormSpin6.measured,
    MellinOddKKTwist29Charge7Depth10Band0NormSpin7.measured,
    MellinOddKKTwist29Charge7Depth10Band0NormSpin8.measured,
    MellinOddKKTwist29Charge7Depth10Band0NormSpin9.measured,
    MellinOddKKTwist29Charge7Depth10Band0NormSpin10.measured] <;> norm_num
theorem measured:band next7 7 10 1 0 1=3906365907775833532327609189227221593/9512693958489274280490142000536924066938880:=by
  apply MellinOddKKNormalizedCandidateBandBridge.absolute_band next7 grid 7 10 1 0 1 (by norm_num)
  · intro i j hi hj
    apply MellinOddKKTwist29NormalizedP7GridConversion.conversion
    omega
  · rw [normalized_measured]
    decide +kernel
#print axioms normalized_measured
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge7Depth10Band0
