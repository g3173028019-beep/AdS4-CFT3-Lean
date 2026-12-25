import AdS4CFT3.MellinOddKKTwist29NormalizedP5GridConversion
/-! Original pending τ29 absolute trace, measured in the exact original
normalized coordinates and transported to the unchanged absolute value.
No old numeric receipt or definition is re-evaluated or replaced. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth7Band4
open MellinOddKKTwist29SourceGrid (next5)
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem normalized_measured : MellinOddKKNormalizedTrialRows.band grid 5 7 5 4 2=31932414464613805836679536909449/47165120783986987367497067397120000 := by
  decide +kernel
theorem measured:band next5 5 7 5 4 2=4561773494944829405239933844207/12926967571392685759919596797513695232000 := by
  apply MellinOddKKNormalizedCandidateBandBridge.absolute_band next5 grid 5 7 5 4 2 (by norm_num)
  · intro i j hi hj
    apply MellinOddKKTwist29NormalizedP5GridConversion.conversion
    omega
  · rw [normalized_measured]
    decide +kernel
#print axioms normalized_measured
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth7Band4
