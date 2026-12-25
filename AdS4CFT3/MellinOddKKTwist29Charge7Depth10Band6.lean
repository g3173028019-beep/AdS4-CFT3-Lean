import AdS4CFT3.MellinOddKKTwist29NormalizedP7GridConversion
/-! New original pending absolute τ29 band, independently checked
in its original normalized coordinates and transported back by the
exact candidate conversion. The absolute trace theorem is unchanged. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge7Depth10Band6
open MellinOddKKTwist29SourceGrid (next7)
open MellinOddKKTwist29NormalizedP7Grid (grid)
open MellinOddKKClosedRadialBands (band)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem normalized_measured : MellinOddKKNormalizedTrialRows.band grid 7 10 1 6 3=7852188710765621314536111271904616369/240352692217430038503951544927484284764160 := by
  decide +kernel
theorem measured:band next7 7 10 1 6 3=28791358606140611486632407996983593353/16565847094370562653810814173463532242206720:=by
  apply MellinOddKKNormalizedCandidateBandBridge.absolute_band next7 grid 7 10 1 6 3 (by norm_num)
  · intro i j hi hj
    apply MellinOddKKTwist29NormalizedP7GridConversion.conversion
    omega
  · rw [normalized_measured]
    decide +kernel
#print axioms normalized_measured
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge7Depth10Band6
