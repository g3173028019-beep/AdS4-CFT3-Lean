import AdS4CFT3.MellinOddKKTwist29NormalizedP7GridConversion
/-! New original pending absolute τ29 band, independently checked
in its original normalized coordinates and transported back by the
exact candidate conversion. The absolute trace theorem is unchanged. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge7Depth8Band4
open MellinOddKKTwist29SourceGrid (next7)
open MellinOddKKTwist29NormalizedP7Grid (grid)
open MellinOddKKClosedRadialBands (band)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem normalized_measured : MellinOddKKNormalizedTrialRows.band grid 7 8 3 4 2=241015151432001872419629374343944629/240609072076684942278475852569267666944 := by
  decide +kernel
theorem measured:band next7 7 8 3 4 2=241015151432001872419629374343944629/1442039904902397656782634506789268377042944:=by
  apply MellinOddKKNormalizedCandidateBandBridge.absolute_band next7 grid 7 8 3 4 2 (by norm_num)
  · intro i j hi hj
    apply MellinOddKKTwist29NormalizedP7GridConversion.conversion
    omega
  · rw [normalized_measured]
    decide +kernel
#print axioms normalized_measured
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge7Depth8Band4
