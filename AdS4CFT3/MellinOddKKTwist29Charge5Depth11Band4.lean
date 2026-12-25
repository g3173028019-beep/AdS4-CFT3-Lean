import AdS4CFT3.MellinOddKKTwist29NormalizedP5GridConversion
/-! New original pending absolute τ29 band, independently checked
in its original normalized coordinates and transported back by the
exact candidate conversion. The absolute trace theorem is unchanged. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth11Band4
open MellinOddKKTwist29SourceGrid (next5)
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKClosedRadialBands (band)
open MellinOddKKNormalizedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem normalized_measured : MellinOddKKNormalizedTrialRows.band grid 5 11 1 4 2=47797728763166692178086309038402487255/5026657353714791566652289925573809130176512 := by
  decide +kernel
theorem measured:band next5 5 11 1 4 2=28678637257900015306851785423041492353/58492012843226665502863010043040688060235776:=by
  apply MellinOddKKNormalizedCandidateBandBridge.absolute_band next5 grid 5 11 1 4 2 (by norm_num)
  · intro i j hi hj
    apply MellinOddKKTwist29NormalizedP5GridConversion.conversion
    omega
  · rw [normalized_measured]
    decide +kernel
#print axioms normalized_measured
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth11Band4
