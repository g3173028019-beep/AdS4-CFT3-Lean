import AdS4CFT3.MellinOddKKIndividualTraceStrips
import AdS4CFT3.MellinOddKKNineteenIntegerChargeGrid
/-! Exact ancestor traces for twist 19, charge 3; the current radial primary is withheld from every strip. -/
namespace AdS4CFT3.MellinOddKKNineteenTraceQ4Data
open MellinOddKKNineteenIntegerChargeGrid (at3)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
set_option maxHeartbeats 650000000
set_option maxRecDepth 220000
theorem r0s0 : strip at3 3 4 4 0 0 5 = 57552167715652918660899/150651793639814702563328 := by decide +kernel
theorem r0s5 : strip at3 3 4 4 0 5 2 = -274909638074620671/583799367896223711232 := by decide +kernel
theorem r0s7 : strip at3 3 4 4 0 7 1 = 36096718734219/3692951694443806720 := by decide +kernel
theorem r0s8 : strip at3 3 4 4 0 8 1 = 983887905/18014398509481984 := by decide +kernel
theorem r1s0 : strip at3 3 4 4 1 0 5 = 5412252517078463410773/7917778927092534083584 := by decide +kernel
theorem r1s5 : strip at3 3 4 4 1 5 2 = -71429438577109430325/191486192669961377284096 := by decide +kernel
theorem r1s7 : strip at3 3 4 4 1 7 1 = -57788756025/738590338888761344 := by decide +kernel
theorem r2s0 : strip at3 3 4 4 2 0 5 = 3236345001270878047601025/6227333126158278056738816 := by decide +kernel
theorem r2s5 : strip at3 3 4 4 2 5 2 = 917679243562532709/59839435209362930401280 := by decide +kernel
theorem r3s0 : strip at3 3 4 4 3 0 5 = 2155843623920595666133305/11222886073516017596760064 := by decide +kernel
theorem r3s5 : strip at3 3 4 4 3 5 1 = -5818239246225/244242592691277266944 := by decide +kernel
theorem r4s0 : strip at3 3 4 4 4 0 4 = 6333279894884267295525/222404754505652787740672 := by decide +kernel
end AdS4CFT3.MellinOddKKNineteenTraceQ4Data
