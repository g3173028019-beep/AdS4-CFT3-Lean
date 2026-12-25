import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
import AdS4CFT3.MellinOddKKCachedLegContraction
/-! A bounded collection of physical ancestral strips, separated from the longer angular bank. -/
namespace AdS4CFT3.MellinOddKKTenTraceP7R5DataBody1
open MellinOddKKIndividualTraceStrips (strip product)
open MellinOddKKTwentyOneSourceGrid (grid7)
open MellinOddKKTriangularReplay (addTerms)
set_option maxHeartbeats 800000000
set_option maxRecDepth 270000
theorem r1s3 : strip grid7 7 5 2 1 3 2=-1055966380000702425/19856159527698681561088 := by rw [←MellinOddKKCachedLegContraction.strip_exact];decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP7R5DataBody1
