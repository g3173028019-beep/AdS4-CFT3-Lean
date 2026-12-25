import AdS4CFT3.MellinOddKKTwist29Charge5Depth8Band0NormSpin0
import AdS4CFT3.MellinOddKKTwist29Charge5Depth8Band0NormSpin2
import AdS4CFT3.MellinOddKKTwist29Charge5Depth8Band0NormSpin4
import AdS4CFT3.MellinOddKKTwist29Charge5Depth8Band0NormSpin5
import AdS4CFT3.MellinOddKKTwist29Charge5Depth8Band0NormSpin6
import AdS4CFT3.MellinOddKKTwist29Charge5Depth8Band0NormSpin7
import AdS4CFT3.MellinOddKKTwist29Charge5Depth8Band0NormSpin8
import AdS4CFT3.MellinOddKKTwist29NormalizedP5GridConversion
/-! New original pending absolute τ29 band, independently checked
in its original normalized coordinates and transported back by the
exact candidate conversion. The absolute trace theorem is unchanged. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth8Band0
open MellinOddKKTwist29SourceGrid (next5)
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKClosedRadialBands (band)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem normalized_measured : MellinOddKKNormalizedTrialRows.band grid 5 8 4 0 1=1116485605393776349269091203519235/20981935233476407469241088682527555584 := by
  simp only [MellinOddKKNormalizedTrialRows.band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 5 8 4 0 0 2 7,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 8 4 0 2 2 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 8 4 0 4 1 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 8 4 0 5 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 8 4 0 6 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 8 4 0 7 1 1]
  rw [MellinOddKKTwist29Charge5Depth8Band0NormSpin0.measured,
    MellinOddKKTwist29Charge5Depth8Band0NormSpin2.measured,
    MellinOddKKTwist29Charge5Depth8Band0NormSpin4.measured,
    MellinOddKKTwist29Charge5Depth8Band0NormSpin5.measured,
    MellinOddKKTwist29Charge5Depth8Band0NormSpin6.measured,
    MellinOddKKTwist29Charge5Depth8Band0NormSpin7.measured,
    MellinOddKKTwist29Charge5Depth8Band0NormSpin8.measured] <;> norm_num
theorem measured:band next5 5 8 4 0 1=223297121078755269853818240703847/466553763497371498741732513077086562287616:=by
  apply MellinOddKKNormalizedCandidateBandBridge.absolute_band next5 grid 5 8 4 0 1 (by norm_num)
  · intro i j hi hj
    apply MellinOddKKTwist29NormalizedP5GridConversion.conversion
    omega
  · rw [normalized_measured]
    decide +kernel
#print axioms normalized_measured
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth8Band0
