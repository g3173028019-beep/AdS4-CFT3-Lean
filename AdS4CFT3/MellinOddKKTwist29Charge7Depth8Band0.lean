import AdS4CFT3.MellinOddKKTwist29Charge7Depth8Band0NormSpin0
import AdS4CFT3.MellinOddKKTwist29Charge7Depth8Band0NormSpin2
import AdS4CFT3.MellinOddKKTwist29Charge7Depth8Band0NormSpin4
import AdS4CFT3.MellinOddKKTwist29Charge7Depth8Band0NormSpin5
import AdS4CFT3.MellinOddKKTwist29Charge7Depth8Band0NormSpin6
import AdS4CFT3.MellinOddKKTwist29Charge7Depth8Band0NormSpin7
import AdS4CFT3.MellinOddKKTwist29Charge7Depth8Band0NormSpin8
import AdS4CFT3.MellinOddKKTwist29NormalizedP7GridConversion
/-! New original pending absolute τ29 band, independently checked
in its original normalized coordinates and transported back by the
exact candidate conversion. The absolute trace theorem is unchanged. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge7Depth8Band0
open MellinOddKKTwist29SourceGrid (next7)
open MellinOddKKTwist29NormalizedP7Grid (grid)
open MellinOddKKClosedRadialBands (band)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem normalized_measured : MellinOddKKNormalizedTrialRows.band grid 7 8 3 0 1=19232442889902694350712882768585/154017593469900224223678234259095552 := by
  simp only [MellinOddKKNormalizedTrialRows.band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 7 8 3 0 0 2 7,
    MellinOddKKNormalizedTrialRows.strip_append grid 7 8 3 0 2 2 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 7 8 3 0 4 1 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 7 8 3 0 5 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 7 8 3 0 6 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 7 8 3 0 7 1 1]
  rw [MellinOddKKTwist29Charge7Depth8Band0NormSpin0.measured,
    MellinOddKKTwist29Charge7Depth8Band0NormSpin2.measured,
    MellinOddKKTwist29Charge7Depth8Band0NormSpin4.measured,
    MellinOddKKTwist29Charge7Depth8Band0NormSpin5.measured,
    MellinOddKKTwist29Charge7Depth8Band0NormSpin6.measured,
    MellinOddKKTwist29Charge7Depth8Band0NormSpin7.measured,
    MellinOddKKTwist29Charge7Depth8Band0NormSpin8.measured] <;> norm_num
theorem measured:band next7 7 8 3 0 1=19232442889902694350712882768585/923072076724710250148517045962174103552:=by
  apply MellinOddKKNormalizedCandidateBandBridge.absolute_band next7 grid 7 8 3 0 1 (by norm_num)
  · intro i j hi hj
    apply MellinOddKKTwist29NormalizedP7GridConversion.conversion
    omega
  · rw [normalized_measured]
    decide +kernel
#print axioms normalized_measured
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge7Depth8Band0
