import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band2NormShell2
import AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band2NormShell3
import AdS4CFT3.MellinOddKKTwist29NormalizedP5GridConversion
/-! New original pending absolute τ29 band, independently checked
in its original normalized coordinates and transported back by the
exact candidate conversion. The absolute trace theorem is unchanged. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band2
open MellinOddKKTwist29SourceGrid (next5)
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKClosedRadialBands (band)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem normalized_measured : MellinOddKKNormalizedTrialRows.band grid 5 10 2 2 2=3233544522949625346605414735874827447170385/71235903020338383035758758216509932814437711872 := by
  simp only [MellinOddKKNormalizedTrialRows.band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKTwist29Charge5Depth10Band2NormShell2.measured,
    MellinOddKKTwist29Charge5Depth10Band2NormShell3.measured] <;> norm_num
theorem measured:band next5 5 10 2 2 2=461934931849946478086487819410689635310055/3627440668485544887825552430829211310743581884416:=by
  apply MellinOddKKNormalizedCandidateBandBridge.absolute_band next5 grid 5 10 2 2 2 (by norm_num)
  · intro i j hi hj
    apply MellinOddKKTwist29NormalizedP5GridConversion.conversion
    omega
  · rw [normalized_measured]
    decide +kernel
#print axioms normalized_measured
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth10Band2
