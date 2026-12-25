import AdS4CFT3.MellinOddKKTwist29Charge5Depth11Band2NormShell2
import AdS4CFT3.MellinOddKKTwist29Charge5Depth11Band2NormShell3
import AdS4CFT3.MellinOddKKTwist29NormalizedP5GridConversion
/-! New original pending absolute τ29 band, independently checked
in its original normalized coordinates and transported back by the
exact candidate conversion. The absolute trace theorem is unchanged. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth11Band2
open MellinOddKKTwist29SourceGrid (next5)
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKClosedRadialBands (band)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem normalized_measured : MellinOddKKNormalizedTrialRows.band grid 5 11 1 2 2=1507391206973112777400449019852019328863261/128360722184460917446032875539452789948187410432 := by
  simp only [MellinOddKKNormalizedTrialRows.band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKTwist29Charge5Depth11Band2NormShell2.measured,
    MellinOddKKTwist29Charge5Depth11Band2NormShell3.measured] <;> norm_num
theorem measured:band next5 5 11 1 2 2=1507391206973112777400449019852019328863261/2489420066607726883801849707431811683843634626560:=by
  apply MellinOddKKNormalizedCandidateBandBridge.absolute_band next5 grid 5 11 1 2 2 (by norm_num)
  · intro i j hi hj
    apply MellinOddKKTwist29NormalizedP5GridConversion.conversion
    omega
  · rw [normalized_measured]
    decide +kernel
#print axioms normalized_measured
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth11Band2
