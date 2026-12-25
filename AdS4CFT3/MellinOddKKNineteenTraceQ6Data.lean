import AdS4CFT3.MellinOddKKIndividualTraceStrips
import AdS4CFT3.MellinOddKKNineteenIntegerChargeGrid
/-! Exact ancestor traces for twist 19, charge 3; the current radial primary is withheld from every strip. -/
namespace AdS4CFT3.MellinOddKKNineteenTraceQ6Data
open MellinOddKKNineteenIntegerChargeGrid (at3)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
set_option maxHeartbeats 650000000
set_option maxRecDepth 220000
theorem r0s0 : strip at3 3 6 2 0 0 5 = 275308783468028195238575/17378087927942732587204608 := by decide +kernel
theorem r0s5 : strip at3 3 6 2 0 5 2 = 8814605305779475/157677954275542564864 := by decide +kernel
theorem r0s7 : strip at3 3 6 2 0 7 1 = 309983709035/392376117534654464 := by decide +kernel
theorem r0s8 : strip at3 3 6 2 0 8 1 = 14259245/562949953421312 := by decide +kernel
theorem r1s0 : strip at3 3 6 2 1 0 5 = 36204935177742171223225/1039314525862954373480448 := by decide +kernel
theorem r1s5 : strip at3 3 6 2 1 5 2 = 7381462537144544375/206873476009511845101568 := by decide +kernel
theorem r1s7 : strip at3 3 6 2 1 7 1 = -3041513475/46161896180547584 := by decide +kernel
theorem r2s0 : strip at3 3 6 2 2 0 5 = 187538678204821304909840525/5093680491254339384427675648 := by decide +kernel
theorem r2s5 : strip at3 3 6 2 2 5 2 = 11087584057773735/1816554283141374672896 := by decide +kernel
theorem r3s0 : strip at3 3 6 2 3 0 5 = 15109174665240795530023175/655701413316885132689276928 := by decide +kernel
theorem r3s5 : strip at3 3 6 2 3 5 1 = -798581857325/7632581021602414592 := by decide +kernel
theorem r4s0 : strip at3 3 6 2 4 0 5 = 131161320116493000379371005/14917207152959136768681050112 := by decide +kernel
theorem r5s0 : strip at3 3 6 2 5 0 4 = 156383968958550289125925/81962676664610641586159616 := by decide +kernel
theorem r6s0 : strip at3 3 6 2 6 0 2 = 59403066319332031625/326774273756655935029248 := by decide +kernel
end AdS4CFT3.MellinOddKKNineteenTraceQ6Data
