import AdS4CFT3.MellinOddKKTwist29NormalizedP5GridConversion
/-! Original pending τ29 absolute trace, measured in the exact original
normalized coordinates and transported to the unchanged absolute value.
No old numeric receipt or definition is re-evaluated or replaced. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth7Band0Shell0Spin4
open MellinOddKKTwist29SourceGrid (next5)
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKClosedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem normalized_measured : MellinOddKKNormalizedTrialRows.strip grid 5 7 5 0 4 1=42187297225660381613/2927292423815246643200 := by
  decide +kernel
theorem measured : strip next5 5 7 5 0 4 1=2766281346654016451481/368259960856459302626058567680 := by
  apply MellinOddKKNormalizedCandidateBandBridge.absolute_strip next5 grid 5 7 5 0 4 1 (by norm_num)
  · intro j hj
    apply MellinOddKKTwist29NormalizedP5GridConversion.conversion
    omega
  · rw [normalized_measured]
    decide +kernel
#print axioms normalized_measured
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth7Band0Shell0Spin4
