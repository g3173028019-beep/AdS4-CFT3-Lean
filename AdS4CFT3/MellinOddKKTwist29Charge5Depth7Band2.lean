import AdS4CFT3.MellinOddKKTwist29NormalizedP5GridConversion
/-! Original pending τ29 absolute trace, measured in the exact original
normalized coordinates and transported to the unchanged absolute value.
No old numeric receipt or definition is re-evaluated or replaced. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth7Band2
open MellinOddKKTwist29SourceGrid (next5)
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem normalized_measured : MellinOddKKNormalizedTrialRows.band grid 5 7 5 2 2=17674846922257748264265166219341551/9055703190525501574559436940247040000 := by
  decide +kernel
theorem measured:band next5 5 7 5 2 2=17674846922257748264265166219341551/17373844415951769661331938095858406391808000 := by
  apply MellinOddKKNormalizedCandidateBandBridge.absolute_band next5 grid 5 7 5 2 2 (by norm_num)
  · intro i j hi hj
    apply MellinOddKKTwist29NormalizedP5GridConversion.conversion
    omega
  · rw [normalized_measured]
    decide +kernel
#print axioms normalized_measured
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth7Band2
