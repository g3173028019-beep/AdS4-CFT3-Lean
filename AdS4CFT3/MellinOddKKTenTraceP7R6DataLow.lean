import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
import AdS4CFT3.MellinOddKKCachedLegContraction
/-! A bounded collection of physical ancestral strips, separated from the longer angular bank. -/
namespace AdS4CFT3.MellinOddKKTenTraceP7R6DataLow
open MellinOddKKIndividualTraceStrips (strip product)
open MellinOddKKTwentyOneSourceGrid (grid7)
open MellinOddKKTriangularReplay (addTerms)
set_option maxHeartbeats 800000000
set_option maxRecDepth 270000
theorem r0s0 : strip grid7 7 6 1 0 0 3=9947455507384841425/300637593014001205248 := by rw [←MellinOddKKCachedLegContraction.strip_exact];decide +kernel
theorem r1s0 : strip grid7 7 6 1 1 0 3=2848160473463658940175/27765134371480569643008 := by rw [←MellinOddKKCachedLegContraction.strip_exact];decide +kernel
theorem r2s0 : strip grid7 7 6 1 2 0 3=43823936284152707378375/308308679583315492077568 := by rw [←MellinOddKKCachedLegContraction.strip_exact];decide +kernel
theorem r2s3 : strip grid7 7 6 1 2 3 2=-189712257577590708891/324129240472035864346624 := by rw [←MellinOddKKCachedLegContraction.strip_exact];decide +kernel
theorem r3s0 : strip grid7 7 6 1 3 0 3=2869997137751550649075/25872057027970530803712 := by rw [←MellinOddKKCachedLegContraction.strip_exact];decide +kernel
theorem r3s3 : strip grid7 7 6 1 3 3 2=-151343264842103319/1983308289601618051072 := by rw [←MellinOddKKCachedLegContraction.strip_exact];decide +kernel
theorem r4s0 : strip grid7 7 6 1 4 0 3=9378171202711972471061825/184396618452602965670756352 := by rw [←MellinOddKKCachedLegContraction.strip_exact];decide +kernel
theorem r4s3 : strip grid7 7 6 1 4 3 1=250152239613/43508869112004608 := by rw [←MellinOddKKCachedLegContraction.strip_exact];decide +kernel
theorem r5s0 : strip grid7 7 6 1 5 0 3=28141448311879164575/2184017358879979470848 := by rw [←MellinOddKKCachedLegContraction.strip_exact];decide +kernel
theorem r6s0 : strip grid7 7 6 1 6 0 1=18938978765625/13560947994001408 := by rw [←MellinOddKKCachedLegContraction.strip_exact];decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP7R6DataLow
