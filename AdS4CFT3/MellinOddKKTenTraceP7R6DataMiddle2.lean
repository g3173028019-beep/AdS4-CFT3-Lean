import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
import AdS4CFT3.MellinOddKKCachedLegContraction
/-! A bounded collection of physical ancestral strips, separated from the longer angular bank. -/
namespace AdS4CFT3.MellinOddKKTenTraceP7R6DataMiddle2
open MellinOddKKIndividualTraceStrips (strip product)
open MellinOddKKTwentyOneSourceGrid (grid7)
open MellinOddKKTriangularReplay (addTerms)
set_option maxHeartbeats 800000000
set_option maxRecDepth 270000
theorem r2s5 : strip grid7 7 6 1 2 5 1=202082555565/135832566983819264 := by rw [←MellinOddKKCachedLegContraction.strip_exact];decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP7R6DataMiddle2
