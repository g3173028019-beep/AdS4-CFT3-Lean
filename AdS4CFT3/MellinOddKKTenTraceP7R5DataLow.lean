import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
import AdS4CFT3.MellinOddKKCachedLegContraction
/-! A bounded collection of physical ancestral strips, separated from the longer angular bank. -/
namespace AdS4CFT3.MellinOddKKTenTraceP7R5DataLow
open MellinOddKKIndividualTraceStrips (strip product)
open MellinOddKKTwentyOneSourceGrid (grid7)
open MellinOddKKTriangularReplay (addTerms)
set_option maxHeartbeats 800000000
set_option maxRecDepth 270000
theorem r0s0 : strip grid7 7 5 2 0 0 3=108485339041505755155/247819022541455884288 := by rw [←MellinOddKKCachedLegContraction.strip_exact];decide +kernel
theorem r1s0 : strip grid7 7 5 2 1 0 3=35290684157527887243105/28793472681535405555712 := by rw [←MellinOddKKCachedLegContraction.strip_exact];decide +kernel
theorem r2s0 : strip grid7 7 5 2 2 0 3=1399783847764342163750875/959182558703648197574656 := by rw [←MellinOddKKCachedLegContraction.strip_exact];decide +kernel
theorem r2s3 : strip grid7 7 5 2 2 3 2=546661599987341233539/266929962741676594167808 := by rw [←MellinOddKKCachedLegContraction.strip_exact];decide +kernel
theorem r3s0 : strip grid7 7 5 2 3 0 3=48870600110517439430175/53660562724679619444736 := by rw [←MellinOddKKCachedLegContraction.strip_exact];decide +kernel
theorem r3s3 : strip grid7 7 5 2 3 3 2=1607498370500268267/2266638045258992058368 := by rw [←MellinOddKKCachedLegContraction.strip_exact];decide +kernel
theorem r4s0 : strip grid7 7 5 2 4 0 3=62478141663904369108775/211767577895610641022976 := by rw [←MellinOddKKCachedLegContraction.strip_exact];decide +kernel
theorem r4s3 : strip grid7 7 5 2 4 3 1=-750456718839/174035476448018432 := by rw [←MellinOddKKCachedLegContraction.strip_exact];decide +kernel
theorem r5s0 : strip grid7 7 5 2 5 0 2=4264466280337002375/108186618396531490816 := by rw [←MellinOddKKCachedLegContraction.strip_exact];decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP7R5DataLow
