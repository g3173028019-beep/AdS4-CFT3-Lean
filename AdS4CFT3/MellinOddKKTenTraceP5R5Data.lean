import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
import AdS4CFT3.MellinOddKKIndividualTraceStrips
/-! Individually replayable ancestor strips for a single new τ=21 Ward source. -/
namespace AdS4CFT3.MellinOddKKTenTraceP5R5Data
open MellinOddKKTwentyOneSourceGrid (grid5 row5)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
set_option maxHeartbeats 800000000
set_option maxRecDepth 270000
theorem r0s0 : strip grid5 5 5 3 0 0 5=3027346701419937173359273/8318515493198441931079680 := by decide +kernel
theorem r0s5 : strip grid5 5 5 3 0 5 2=745093340741020079925/1314116739651330925133824 := by decide +kernel
theorem r0s7 : strip grid5 5 5 3 0 7 1=-4447778704369/683984193406894080 := by decide +kernel
theorem r0s8 : strip grid5 5 5 3 0 8 1=-333666333/5629499534213120 := by decide +kernel
theorem r1s0 : strip grid5 5 5 3 1 0 5=11006316727244282885959939189/12192864084155616260480040960 := by decide +kernel
theorem r1s5 : strip grid5 5 5 3 1 5 2=188935731685159448255/1719549018530138755694592 := by decide +kernel
theorem r1s7 : strip grid5 5 5 3 1 7 1=57644423837/341992096703447040 := by decide +kernel
theorem r2s0 : strip grid5 5 5 3 2 0 5=1959810197170001858439219545/2016512136994967304617852928 := by decide +kernel
theorem r2s5 : strip grid5 5 5 3 2 5 2=-12252989771462761559/280212677900380321873920 := by decide +kernel
theorem r3s0 : strip grid5 5 5 3 3 0 5=91357613506866931990339496957/163841611130841093500200550400 := by decide +kernel
theorem r3s5 : strip grid5 5 5 3 3 5 1=7717517279703/34271601515917475840 := by decide +kernel
theorem r4s0 : strip grid5 5 5 3 4 0 5=27553646302633976082370561/163677933197643450050150400 := by decide +kernel
theorem r5s0 : strip grid5 5 5 3 5 0 3=11145723446249069038781/525767779602895384608768 := by decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP5R5Data
