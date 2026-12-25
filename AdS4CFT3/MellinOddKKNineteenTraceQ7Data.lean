import AdS4CFT3.MellinOddKKIndividualTraceStrips
import AdS4CFT3.MellinOddKKNineteenIntegerChargeGrid
/-! Exact ancestor traces for twist 19, charge 3; the current radial primary is withheld from every strip. -/
namespace AdS4CFT3.MellinOddKKNineteenTraceQ7Data
open MellinOddKKNineteenIntegerChargeGrid (at3)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
set_option maxHeartbeats 650000000
set_option maxRecDepth 220000
theorem r0s0 : strip at3 3 7 1 0 0 5 = 9884732260255284812531/8228261329518339293184000 := by decide +kernel
theorem r0s5 : strip at3 3 7 1 0 5 2 = -850047266299731/225254220393632235520 := by decide +kernel
theorem r0s7 : strip at3 3 7 1 0 7 1 = 24974896947/613087683647897600 := by decide +kernel
theorem r0s8 : strip at3 3 7 1 0 8 1 = -6111105/1337006139375616 := by decide +kernel
theorem r1s0 : strip at3 3 7 1 1 0 5 = 3668682889868833696198099/1306071920834445996007096320 := by decide +kernel
theorem r1s5 : strip at3 3 7 1 1 5 2 = -2251350898281596805/1632822792789361348837376 := by decide +kernel
theorem r1s7 : strip at3 3 7 1 1 7 1 = 3041513475/196188058767327232 := by decide +kernel
theorem r2s0 : strip at3 3 7 1 2 0 5 = 43555733746984801522980197/13264792945974842146947072000 := by decide +kernel
theorem r2s5 : strip at3 3 7 1 2 5 2 = 176236893321477/8920579068997822054400 := by decide +kernel
theorem r3s0 : strip at3 3 7 1 3 0 5 = 228078332283752800914929743/95623122775379081850519552000 := by decide +kernel
theorem r3s5 : strip at3 3 7 1 3 5 1 = 2395745571975/49611776640415694848 := by decide +kernel
theorem r4s0 : strip at3 3 7 1 4 0 5 = 3521163572189985177185131/3107751490199820160141885440 := by decide +kernel
theorem r5s0 : strip at3 3 7 1 5 0 4 = 5020746629057967067757483/14514223992691467780882432000 := by decide +kernel
theorem r6s0 : strip at3 3 7 1 6 0 3 = 7320941756604551258309/117928069940618175719669760 := by decide +kernel
theorem r7s0 : strip at3 3 7 1 7 0 1 = 140062563711231/28090535130431488000 := by decide +kernel
end AdS4CFT3.MellinOddKKNineteenTraceQ7Data
