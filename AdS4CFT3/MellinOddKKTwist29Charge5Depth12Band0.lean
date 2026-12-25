import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band0NormSpin0
import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band0NormSpin2
import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band0NormSpin4
import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band0NormSpin5
import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band0NormSpin6
import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band0NormSpin7
import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band0NormSpin8
import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band0NormSpin9
import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band0NormSpin10
import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band0NormSpin11
import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band0NormSpin12
import AdS4CFT3.MellinOddKKTwist29NormalizedP5GridConversion
/-! New original pending absolute τ29 band, independently checked
in its original normalized coordinates and transported back by the
exact candidate conversion. The absolute trace theorem is unchanged. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band0
open MellinOddKKTwist29SourceGrid (next5)
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKClosedRadialBands (band)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem normalized_measured : MellinOddKKNormalizedTrialRows.band grid 5 12 0 0 1=119068479013498469447391113679637074444615473/680987410325982130450532308125096906672488998502400 := by
  simp only [MellinOddKKNormalizedTrialRows.band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 5 12 0 0 0 2 11,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 12 0 0 2 2 9,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 12 0 0 4 1 8,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 12 0 0 5 1 7,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 12 0 0 6 1 6,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 12 0 0 7 1 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 12 0 0 8 1 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 12 0 0 9 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 12 0 0 10 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 12 0 0 11 1 1]
  rw [MellinOddKKTwist29Charge5Depth12Band0NormSpin0.measured,
    MellinOddKKTwist29Charge5Depth12Band0NormSpin2.measured,
    MellinOddKKTwist29Charge5Depth12Band0NormSpin4.measured,
    MellinOddKKTwist29Charge5Depth12Band0NormSpin5.measured,
    MellinOddKKTwist29Charge5Depth12Band0NormSpin6.measured,
    MellinOddKKTwist29Charge5Depth12Band0NormSpin7.measured,
    MellinOddKKTwist29Charge5Depth12Band0NormSpin8.measured,
    MellinOddKKTwist29Charge5Depth12Band0NormSpin9.measured,
    MellinOddKKTwist29Charge5Depth12Band0NormSpin10.measured,
    MellinOddKKTwist29Charge5Depth12Band0NormSpin11.measured,
    MellinOddKKTwist29Charge5Depth12Band0NormSpin12.measured] <;> norm_num
theorem measured:band next5 5 12 0 0 1=119068479013498469447391113679637074444615473/680987410325982130450532308125096906672488998502400:=by
  apply MellinOddKKNormalizedCandidateBandBridge.absolute_band next5 grid 5 12 0 0 1 (by norm_num)
  · intro i j hi hj
    apply MellinOddKKTwist29NormalizedP5GridConversion.conversion
    omega
  · rw [normalized_measured]
    decide +kernel
#print axioms normalized_measured
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band0
