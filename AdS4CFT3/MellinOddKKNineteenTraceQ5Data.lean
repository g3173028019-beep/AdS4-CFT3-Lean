import AdS4CFT3.MellinOddKKIndividualTraceStrips
import AdS4CFT3.MellinOddKKNineteenIntegerChargeGrid
/-! Exact ancestor traces for twist 19, charge 3; the current radial primary is withheld from every strip. -/
namespace AdS4CFT3.MellinOddKKNineteenTraceQ5Data
open MellinOddKKNineteenIntegerChargeGrid (at3)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
set_option maxHeartbeats 650000000
set_option maxRecDepth 220000
theorem r0s0 : strip at3 3 5 3 0 0 5 = 3849796680775433597835/39008053710309164056576 := by decide +kernel
theorem r0s5 : strip at3 3 5 3 0 5 2 = 151088124981056895/458699503347032915968 := by decide +kernel
theorem r0s7 : strip at3 3 5 3 0 7 1 = -116143664637/23080948090273792 := by decide +kernel
theorem r0s8 : strip at3 3 5 3 0 8 1 = -59888829/1125899906842624 := by decide +kernel
theorem r1s0 : strip at3 3 5 3 1 0 5 = 71878854411375156802689/360824496820359767523328 := by decide +kernel
theorem r1s5 : strip at3 3 5 3 1 5 2 = 3427851724858003875/75226718548913398218752 := by decide +kernel
theorem r1s7 : strip at3 3 5 3 1 7 1 = 19262918675/184647584722190336 := by decide +kernel
theorem r2s0 : strip at3 3 5 3 2 0 5 = 148108719432635048974545/806217235082991355559936 := by decide +kernel
theorem r2s5 : strip at3 3 5 3 2 5 2 = -1838934646445977/106856134302433804288 := by decide +kernel
theorem r3s0 : strip at3 3 5 3 3 0 5 = 7055488603837263545407311/75554072316348904178188288 := by decide +kernel
theorem r3s5 : strip at3 3 5 3 3 5 1 = 2395745571975/30530324086409658368 := by decide +kernel
theorem r4s0 : strip at3 3 5 3 4 0 5 = 241518107858756776299531/9444259039543613022273536 := by decide +kernel
theorem r5s0 : strip at3 3 5 3 5 0 3 = 17776521317504270895/5983059258500863492096 := by decide +kernel
end AdS4CFT3.MellinOddKKNineteenTraceQ5Data
