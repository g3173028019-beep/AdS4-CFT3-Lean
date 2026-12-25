import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
import AdS4CFT3.MellinOddKKCachedLegContraction
/-! A bounded collection of physical ancestral strips, separated from the longer angular bank. -/
namespace AdS4CFT3.MellinOddKKTenTraceP7R7DataLow
open MellinOddKKIndividualTraceStrips (strip product)
open MellinOddKKTwentyOneSourceGrid (grid7)
open MellinOddKKTriangularReplay (addTerms)
set_option maxHeartbeats 800000000
set_option maxRecDepth 270000
theorem r0s0 : strip grid7 7 7 0 0 0 3=167817746967602093/353021416039168081920 := by rw [←MellinOddKKCachedLegContraction.strip_exact];decide +kernel
theorem r1s0 : strip grid7 7 7 0 1 0 3=833489068518554868143/520596269465260680806400 := by rw [←MellinOddKKCachedLegContraction.strip_exact];decide +kernel
theorem r2s0 : strip grid7 7 7 0 2 0 3=10377316260328209240811/4162167174374759143047168 := by rw [←MellinOddKKCachedLegContraction.strip_exact];decide +kernel
theorem r2s3 : strip grid7 7 7 0 2 3 2=-198987984284588969/7366573647091724189696 := by rw [←MellinOddKKCachedLegContraction.strip_exact];decide +kernel
theorem r3s0 : strip grid7 7 7 0 3 0 3=4443396009767356046539/1940404277097789810278400 := by rw [←MellinOddKKCachedLegContraction.strip_exact];decide +kernel
theorem r3s3 : strip grid7 7 7 0 3 3 2=-17226377480619729/1983308289601618051072 := by rw [←MellinOddKKCachedLegContraction.strip_exact];decide +kernel
theorem r4s0 : strip grid7 7 7 0 4 0 3=6409195709409957942519131/4840411234380827848857354240 := by rw [←MellinOddKKCachedLegContraction.strip_exact];decide +kernel
theorem r4s3 : strip grid7 7 7 0 4 3 1=-83384079871/76140520946008064 := by rw [←MellinOddKKCachedLegContraction.strip_exact];decide +kernel
theorem r5s0 : strip grid7 7 7 0 5 0 3=45486540983405688599/95181837599836943155200 := by rw [←MellinOddKKCachedLegContraction.strip_exact];decide +kernel
theorem r6s0 : strip grid7 7 7 0 6 0 2=65414259796333845/660457155033351323648 := by rw [←MellinOddKKCachedLegContraction.strip_exact];decide +kernel
theorem r7s0 : strip grid7 7 7 0 7 0 0=0 := by rw [←MellinOddKKCachedLegContraction.strip_exact];decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP7R7DataLow
