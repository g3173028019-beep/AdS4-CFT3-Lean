import AdS4CFT3.MellinOddKKTwist29Charge7Depth9Band0NormSpin0
import AdS4CFT3.MellinOddKKTwist29Charge7Depth9Band0NormSpin2
import AdS4CFT3.MellinOddKKTwist29Charge7Depth9Band0NormSpin4
import AdS4CFT3.MellinOddKKTwist29Charge7Depth9Band0NormSpin5
import AdS4CFT3.MellinOddKKTwist29Charge7Depth9Band0NormSpin6
import AdS4CFT3.MellinOddKKTwist29Charge7Depth9Band0NormSpin7
import AdS4CFT3.MellinOddKKTwist29Charge7Depth9Band0NormSpin8
import AdS4CFT3.MellinOddKKTwist29Charge7Depth9Band0NormSpin9
import AdS4CFT3.MellinOddKKTwist29NormalizedP7GridConversion
/-! New original pending absolute τ29 band, independently checked
in its original normalized coordinates and transported back by the
exact candidate conversion. The absolute trace theorem is unchanged. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge7Depth9Band0
open MellinOddKKTwist29SourceGrid (next7)
open MellinOddKKTwist29NormalizedP7Grid (grid)
open MellinOddKKClosedRadialBands (band)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem normalized_measured : MellinOddKKNormalizedTrialRows.band grid 7 9 2 0 1=6968577478092013515987422275191992495/222926588995685185358450169003173014929408 := by
  simp only [MellinOddKKNormalizedTrialRows.band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 7 9 2 0 0 2 8,
    MellinOddKKNormalizedTrialRows.strip_append grid 7 9 2 0 2 2 6,
    MellinOddKKNormalizedTrialRows.strip_append grid 7 9 2 0 4 1 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 7 9 2 0 5 1 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 7 9 2 0 6 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 7 9 2 0 7 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 7 9 2 0 8 1 1]
  rw [MellinOddKKTwist29Charge7Depth9Band0NormSpin0.measured,
    MellinOddKKTwist29Charge7Depth9Band0NormSpin2.measured,
    MellinOddKKTwist29Charge7Depth9Band0NormSpin4.measured,
    MellinOddKKTwist29Charge7Depth9Band0NormSpin5.measured,
    MellinOddKKTwist29Charge7Depth9Band0NormSpin6.measured,
    MellinOddKKTwist29Charge7Depth9Band0NormSpin7.measured,
    MellinOddKKTwist29Charge7Depth9Band0NormSpin8.measured,
    MellinOddKKTwist29Charge7Depth9Band0NormSpin9.measured] <;> norm_num
theorem measured:band next7 7 9 2 0 1=34842887390460067579937111375959962475/378614630602442258898411183617808573633921024:=by
  apply MellinOddKKNormalizedCandidateBandBridge.absolute_band next7 grid 7 9 2 0 1 (by norm_num)
  · intro i j hi hj
    apply MellinOddKKTwist29NormalizedP7GridConversion.conversion
    omega
  · rw [normalized_measured]
    decide +kernel
#print axioms normalized_measured
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge7Depth9Band0
