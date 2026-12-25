import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band1NormSpin0
import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band1NormSpin2
import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band1NormSpin4
import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band1NormSpin5
import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band1NormSpin6
import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band1NormSpin7
import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band1NormSpin8
import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band1NormSpin9
import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band1NormSpin10
import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band1NormSpin11
import AdS4CFT3.MellinOddKKTwist29NormalizedP5GridConversion
/-! New original pending absolute τ29 band, independently checked
in its original normalized coordinates and transported back by the
exact candidate conversion. The absolute trace theorem is unchanged. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band1
open MellinOddKKTwist29SourceGrid (next5)
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKClosedRadialBands (band)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem normalized_measured : MellinOddKKNormalizedTrialRows.band grid 5 12 0 1 1=6114392589927037117095864406344923785302979/9310374750550536939753371400147809270912935526400 := by
  simp only [MellinOddKKNormalizedTrialRows.band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 5 12 0 1 0 2 10,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 12 0 1 2 2 8,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 12 0 1 4 1 7,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 12 0 1 5 1 6,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 12 0 1 6 1 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 12 0 1 7 1 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 12 0 1 8 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 12 0 1 9 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 12 0 1 10 1 1]
  rw [MellinOddKKTwist29Charge5Depth12Band1NormSpin0.measured,
    MellinOddKKTwist29Charge5Depth12Band1NormSpin2.measured,
    MellinOddKKTwist29Charge5Depth12Band1NormSpin4.measured,
    MellinOddKKTwist29Charge5Depth12Band1NormSpin5.measured,
    MellinOddKKTwist29Charge5Depth12Band1NormSpin6.measured,
    MellinOddKKTwist29Charge5Depth12Band1NormSpin7.measured,
    MellinOddKKTwist29Charge5Depth12Band1NormSpin8.measured,
    MellinOddKKTwist29Charge5Depth12Band1NormSpin9.measured,
    MellinOddKKTwist29Charge5Depth12Band1NormSpin10.measured,
    MellinOddKKTwist29Charge5Depth12Band1NormSpin11.measured] <;> norm_num
theorem measured:band next5 5 12 0 1 1=6114392589927037117095864406344923785302979/9310374750550536939753371400147809270912935526400:=by
  apply MellinOddKKNormalizedCandidateBandBridge.absolute_band next5 grid 5 12 0 1 1 (by norm_num)
  · intro i j hi hj
    apply MellinOddKKTwist29NormalizedP5GridConversion.conversion
    omega
  · rw [normalized_measured]
    decide +kernel
#print axioms normalized_measured
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band1
