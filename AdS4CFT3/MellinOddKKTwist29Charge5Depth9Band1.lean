import AdS4CFT3.MellinOddKKTwist29Charge5Depth9Band1NormSpin0
import AdS4CFT3.MellinOddKKTwist29Charge5Depth9Band1NormSpin2
import AdS4CFT3.MellinOddKKTwist29Charge5Depth9Band1NormSpin4
import AdS4CFT3.MellinOddKKTwist29Charge5Depth9Band1NormSpin5
import AdS4CFT3.MellinOddKKTwist29Charge5Depth9Band1NormSpin6
import AdS4CFT3.MellinOddKKTwist29Charge5Depth9Band1NormSpin7
import AdS4CFT3.MellinOddKKTwist29Charge5Depth9Band1NormSpin8
import AdS4CFT3.MellinOddKKTwist29NormalizedP5GridConversion
/-! New original pending absolute τ29 band, independently checked
in its original normalized coordinates and transported back by the
exact candidate conversion. The absolute trace theorem is unchanged. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth9Band1
open MellinOddKKTwist29SourceGrid (next5)
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKClosedRadialBands (band)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem normalized_measured : MellinOddKKNormalizedTrialRows.band grid 5 9 3 1 1=824163462645750197479656980735/17878923299026916785003883359371264 := by
  simp only [MellinOddKKNormalizedTrialRows.band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 5 9 3 1 0 2 7,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 9 3 1 2 2 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 9 3 1 4 1 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 9 3 1 5 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 9 3 1 6 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 9 3 1 7 1 1]
  rw [MellinOddKKTwist29Charge5Depth9Band1NormSpin0.measured,
    MellinOddKKTwist29Charge5Depth9Band1NormSpin2.measured,
    MellinOddKKTwist29Charge5Depth9Band1NormSpin4.measured,
    MellinOddKKTwist29Charge5Depth9Band1NormSpin5.measured,
    MellinOddKKTwist29Charge5Depth9Band1NormSpin6.measured,
    MellinOddKKTwist29Charge5Depth9Band1NormSpin7.measured,
    MellinOddKKTwist29Charge5Depth9Band1NormSpin8.measured] <;> norm_num
theorem measured:band next5 5 9 3 1 1=23547527504164291356561628021/3247077854415631132044812747179819008:=by
  apply MellinOddKKNormalizedCandidateBandBridge.absolute_band next5 grid 5 9 3 1 1 (by norm_num)
  · intro i j hi hj
    apply MellinOddKKTwist29NormalizedP5GridConversion.conversion
    omega
  · rw [normalized_measured]
    decide +kernel
#print axioms normalized_measured
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth9Band1
