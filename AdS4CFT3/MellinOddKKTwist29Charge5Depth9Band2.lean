import AdS4CFT3.MellinOddKKTwist29Charge5Depth9Band2NormShell2
import AdS4CFT3.MellinOddKKTwist29Charge5Depth9Band2NormShell3
import AdS4CFT3.MellinOddKKTwist29NormalizedP5GridConversion
/-! New original pending absolute τ29 band, independently checked
in its original normalized coordinates and transported back by the
exact candidate conversion. The absolute trace theorem is unchanged. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth9Band2
open MellinOddKKTwist29SourceGrid (next5)
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKClosedRadialBands (band)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem normalized_measured : MellinOddKKNormalizedTrialRows.band grid 5 9 3 2 2=153028938695312931774137372519544544657/914560878576638107155678698294253075824640 := by
  simp only [MellinOddKKNormalizedTrialRows.band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKTwist29Charge5Depth9Band2NormShell2.measured,
    MellinOddKKTwist29Charge5Depth9Band2NormShell3.measured] <;> norm_num
theorem measured:band next5 5 9 3 2 2=21861276956473275967733910359934934951/830489153533851678840306520377228096071270400:=by
  apply MellinOddKKNormalizedCandidateBandBridge.absolute_band next5 grid 5 9 3 2 2 (by norm_num)
  · intro i j hi hj
    apply MellinOddKKTwist29NormalizedP5GridConversion.conversion
    omega
  · rw [normalized_measured]
    decide +kernel
#print axioms normalized_measured
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth9Band2
