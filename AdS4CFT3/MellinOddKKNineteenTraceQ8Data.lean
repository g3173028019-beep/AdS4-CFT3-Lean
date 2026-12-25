import AdS4CFT3.MellinOddKKIndividualTraceStrips
import AdS4CFT3.MellinOddKKNineteenIntegerChargeGrid
/-! Exact ancestor traces for twist 19, charge 3; the current radial primary is withheld from every strip. -/
namespace AdS4CFT3.MellinOddKKNineteenTraceQ8Data
open MellinOddKKNineteenIntegerChargeGrid (at3)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
set_option maxHeartbeats 650000000
set_option maxRecDepth 220000
theorem r0s0 : strip at3 3 8 0 0 0 5 = 6655683716781913560479/368200700854228815446016000 := by decide +kernel
theorem r0s5 : strip at3 3 8 0 0 5 2 = -1051594151445087/6222647838374090506240 := by decide +kernel
theorem r0s7 : strip at3 3 8 0 0 7 1 = -7156896747/2452350734591590400 := by decide +kernel
theorem r0s8 : strip at3 3 8 0 0 8 1 = 6111105/45458208738770944 := by decide +kernel
theorem r1s0 : strip at3 3 8 0 1 0 5 = 24658019776012849387/555302687429611392860160 := by decide +kernel
theorem r1s5 : strip at3 3 8 0 1 5 2 = -49236428697488715/408205698197340337209344 := by decide +kernel
theorem r1s7 : strip at3 3 8 0 1 7 1 = -28966795/49047014691831808 := by decide +kernel
theorem r2s0 : strip at3 3 8 0 2 0 5 = 116536414312305127310513/2075443794268172580814848000 := by decide +kernel
theorem r2s5 : strip at3 3 8 0 2 5 2 = -1947078233928647/57983763948485843353600 := by decide +kernel
theorem r3s0 : strip at3 3 8 0 3 0 5 = 1195841368922883641776061/26182521712306177173356544000 := by decide +kernel
theorem r3s5 : strip at3 3 8 0 3 5 1 = -479149114395/136432385761143160832 := by decide +kernel
theorem r4s0 : strip at3 3 8 0 4 0 5 = 1471693090610669836985987/57863372984196651553117962240 := by decide +kernel
theorem r5s0 : strip at3 3 8 0 5 0 4 = 271227661271473349848657/27818929319325313246691328000 := by decide +kernel
theorem r6s0 : strip at3 3 8 0 6 0 3 = 1121231352565261644259/452057601439036340258734080 := by decide +kernel
theorem r7s0 : strip at3 3 8 0 7 0 2 = 1833803589064890429/4836038437519954542592000 := by decide +kernel
theorem r8s0 : strip at3 3 8 0 8 0 0 = 0 := by decide +kernel
end AdS4CFT3.MellinOddKKNineteenTraceQ8Data
