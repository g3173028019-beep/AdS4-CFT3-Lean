import AdS4CFT3.MellinOddKKTwist29Charge7Depth8Band1NormSpin0
import AdS4CFT3.MellinOddKKTwist29Charge7Depth8Band1NormSpin2
import AdS4CFT3.MellinOddKKTwist29Charge7Depth8Band1NormSpin4
import AdS4CFT3.MellinOddKKTwist29Charge7Depth8Band1NormSpin5
import AdS4CFT3.MellinOddKKTwist29Charge7Depth8Band1NormSpin6
import AdS4CFT3.MellinOddKKTwist29Charge7Depth8Band1NormSpin7
import AdS4CFT3.MellinOddKKTwist29NormalizedP7GridConversion
/-! New original pending absolute τ29 band, independently checked
in its original normalized coordinates and transported back by the
exact candidate conversion. The absolute trace theorem is unchanged. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge7Depth8Band1
open MellinOddKKTwist29SourceGrid (next7)
open MellinOddKKTwist29NormalizedP7Grid (grid)
open MellinOddKKClosedRadialBands (band)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem normalized_measured : MellinOddKKNormalizedTrialRows.band grid 7 8 3 1 1=1447989694135672361485193108021/2961876797498081235070735274213376 := by
  simp only [MellinOddKKNormalizedTrialRows.band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 7 8 3 1 0 2 6,
    MellinOddKKNormalizedTrialRows.strip_append grid 7 8 3 1 2 2 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 7 8 3 1 4 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 7 8 3 1 5 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 7 8 3 1 6 1 1]
  rw [MellinOddKKTwist29Charge7Depth8Band1NormSpin0.measured,
    MellinOddKKTwist29Charge7Depth8Band1NormSpin2.measured,
    MellinOddKKTwist29Charge7Depth8Band1NormSpin4.measured,
    MellinOddKKTwist29Charge7Depth8Band1NormSpin5.measured,
    MellinOddKKTwist29Charge7Depth8Band1NormSpin6.measured,
    MellinOddKKTwist29Charge7Depth8Band1NormSpin7.measured] <;> norm_num
theorem measured:band next7 7 8 3 1 1=1447989694135672361485193108021/17751386090859812502856097037734117376:=by
  apply MellinOddKKNormalizedCandidateBandBridge.absolute_band next7 grid 7 8 3 1 1 (by norm_num)
  · intro i j hi hj
    apply MellinOddKKTwist29NormalizedP7GridConversion.conversion
    omega
  · rw [normalized_measured]
    decide +kernel
#print axioms normalized_measured
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge7Depth8Band1
