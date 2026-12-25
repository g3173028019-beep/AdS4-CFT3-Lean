import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band0NormSpin0
import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band0NormSpin2
import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band0NormSpin4
import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band0NormSpin5
import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band0NormSpin6
import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band0NormSpin7
import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band0NormSpin8
import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band0NormSpin9
import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band0NormSpin10
import AdS4CFT3.MellinOddKKTwist29NormalizedP5GridConversion
/-! New original pending absolute τ29 band, independently checked
in its original normalized coordinates and transported back by the
exact candidate conversion. The absolute trace theorem is unchanged. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band0
open MellinOddKKTwist29SourceGrid (next5)
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKClosedRadialBands (band)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem normalized_measured : MellinOddKKNormalizedTrialRows.band grid 5 10 2 0 1=34380893857452891360790934693414173/11242407492491949205265173114964668317696 := by
  simp only [MellinOddKKNormalizedTrialRows.band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 5 10 2 0 0 2 9,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 10 2 0 2 2 7,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 10 2 0 4 1 6,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 10 2 0 5 1 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 10 2 0 6 1 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 10 2 0 7 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 10 2 0 8 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 10 2 0 9 1 1]
  rw [MellinOddKKTwist29Charge5Depth10Band0NormSpin0.measured,
    MellinOddKKTwist29Charge5Depth10Band0NormSpin2.measured,
    MellinOddKKTwist29Charge5Depth10Band0NormSpin4.measured,
    MellinOddKKTwist29Charge5Depth10Band0NormSpin5.measured,
    MellinOddKKTwist29Charge5Depth10Band0NormSpin6.measured,
    MellinOddKKTwist29Charge5Depth10Band0NormSpin7.measured,
    MellinOddKKTwist29Charge5Depth10Band0NormSpin8.measured,
    MellinOddKKTwist29Charge5Depth10Band0NormSpin9.measured,
    MellinOddKKTwist29Charge5Depth10Band0NormSpin10.measured] <;> norm_num
theorem measured:band next5 5 10 2 0 1=34380893857452891360790934693414173/4007363575754208765978095335537118508220416:=by
  apply MellinOddKKNormalizedCandidateBandBridge.absolute_band next5 grid 5 10 2 0 1 (by norm_num)
  · intro i j hi hj
    apply MellinOddKKTwist29NormalizedP5GridConversion.conversion
    omega
  · rw [normalized_measured]
    decide +kernel
#print axioms normalized_measured
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band0
