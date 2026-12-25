import AdS4CFT3.MellinOddKKTwist29NormalizedP5GridConversion
/-! New original pending absolute τ29 band, independently checked
in its original normalized coordinates and transported back by the
exact candidate conversion. The absolute trace theorem is unchanged. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth11Band6
open MellinOddKKTwist29SourceGrid (next5)
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKClosedRadialBands (band)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem normalized_measured : MellinOddKKNormalizedTrialRows.band grid 5 11 1 6 3=51376944413152843669925161646276492563/18992767842161002226271436366514676542996480 := by
  decide +kernel
theorem measured:band next5 5 11 1 6 3=154130833239458531009775484938829477689/1105033765362094674983065388597217544319795200:=by
  apply MellinOddKKNormalizedCandidateBandBridge.absolute_band next5 grid 5 11 1 6 3 (by norm_num)
  · intro i j hi hj
    apply MellinOddKKTwist29NormalizedP5GridConversion.conversion
    omega
  · rw [normalized_measured]
    decide +kernel
#print axioms normalized_measured
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth11Band6
