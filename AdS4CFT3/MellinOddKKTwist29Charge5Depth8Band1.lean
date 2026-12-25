import AdS4CFT3.MellinOddKKTwist29Charge5Depth8Band1NormSpin0
import AdS4CFT3.MellinOddKKTwist29Charge5Depth8Band1NormSpin2
import AdS4CFT3.MellinOddKKTwist29Charge5Depth8Band1NormSpin4
import AdS4CFT3.MellinOddKKTwist29Charge5Depth8Band1NormSpin5
import AdS4CFT3.MellinOddKKTwist29Charge5Depth8Band1NormSpin6
import AdS4CFT3.MellinOddKKTwist29Charge5Depth8Band1NormSpin7
import AdS4CFT3.MellinOddKKTwist29NormalizedP5GridConversion
/-! New original pending absolute τ29 band, independently checked
in its original normalized coordinates and transported back by the
exact candidate conversion. The absolute trace theorem is unchanged. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth8Band1
open MellinOddKKTwist29SourceGrid (next5)
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKClosedRadialBands (band)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem normalized_measured : MellinOddKKNormalizedTrialRows.band grid 5 8 4 1 1=60424495708357201555426176155/331542049310107966118317447446528 := by
  simp only [MellinOddKKNormalizedTrialRows.band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 5 8 4 1 0 2 6,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 8 4 1 2 2 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 8 4 1 4 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 8 4 1 5 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 8 4 1 6 1 1]
  rw [MellinOddKKTwist29Charge5Depth8Band1NormSpin0.measured,
    MellinOddKKTwist29Charge5Depth8Band1NormSpin2.measured,
    MellinOddKKTwist29Charge5Depth8Band1NormSpin4.measured,
    MellinOddKKTwist29Charge5Depth8Band1NormSpin5.measured,
    MellinOddKKTwist29Charge5Depth8Band1NormSpin6.measured,
    MellinOddKKTwist29Charge5Depth8Band1NormSpin7.measured] <;> norm_num
theorem measured:band next5 5 8 4 1 1=12084899141671440311085235231/7372160343745058744355537567583567872:=by
  apply MellinOddKKNormalizedCandidateBandBridge.absolute_band next5 grid 5 8 4 1 1 (by norm_num)
  · intro i j hi hj
    apply MellinOddKKTwist29NormalizedP5GridConversion.conversion
    omega
  · rw [normalized_measured]
    decide +kernel
#print axioms normalized_measured
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth8Band1
