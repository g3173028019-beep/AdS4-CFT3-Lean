import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
import AdS4CFT3.MellinOddKKIndividualTraceStrips
/-! Individually replayable ancestor strips for a single new τ=21 Ward source. -/
namespace AdS4CFT3.MellinOddKKTenTraceP3R7Data
open MellinOddKKTwentyOneSourceGrid (grid3 row3)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
set_option maxHeartbeats 800000000
set_option maxRecDepth 270000
theorem r0s0 : strip grid3 3 7 2 0 0 5=36907107822090307054371/7105467014308623114305536 := by decide +kernel
theorem r0s5 : strip grid3 3 7 2 0 5 2=246609154122643431225/12294195145708132508893184 := by decide +kernel
theorem r0s7 : strip grid3 3 7 2 0 7 1=692799434281955/539909537727684542464 := by decide +kernel
theorem r0s8 : strip grid3 3 7 2 0 8 1=-220517594297/3422735716801576960 := by decide +kernel
theorem r0s9 : strip grid3 3 7 2 0 9 1=-431475759/180143985094819840 := by decide +kernel
theorem r1s0 : strip grid3 3 7 2 1 0 5=1048929673508123639887543381/85858910667398247401710944256 := by decide +kernel
theorem r1s5 : strip grid3 3 7 2 1 5 2=597701571363721522331875/29207934117416095808002981888 := by decide +kernel
theorem r1s7 : strip grid3 3 7 2 1 7 1=20916082632445/84753241387485364224 := by decide +kernel
theorem r1s8 : strip grid3 3 7 2 1 8 1=595454431/90071992547409920 := by decide +kernel
theorem r2s0 : strip grid3 3 7 2 2 0 5=12597025131030615232135797965/880053834340832035867537178624 := by decide +kernel
theorem r2s5 : strip grid3 3 7 2 2 5 2=10220112548309750882515/1378696190857053473454686208 := by decide +kernel
theorem r2s7 : strip grid3 3 7 2 2 7 1=-1061039124145/99344904180165771264 := by decide +kernel
theorem r3s0 : strip grid3 3 7 2 3 0 5=28130979388090809849321575485/2703022491189698395878864191488 := by decide +kernel
theorem r3s5 : strip grid3 3 7 2 3 5 2=1504152399114556859605/1629368225558335923173720064 := by decide +kernel
theorem r4s0 : strip grid3 3 7 2 4 0 5=407592454308544360000393117/82409222292368853532892200960 := by decide +kernel
theorem r4s5 : strip grid3 3 7 2 4 5 1=-33331804367785/2851397246124333989888 := by decide +kernel
theorem r5s0 : strip grid3 3 7 2 5 0 5=6197257641643006485893414621/4102801995555792208030418862080 := by decide +kernel
theorem r6s0 : strip grid3 3 7 2 6 0 4=1086393644996737461687527/4006642573784953328154705920 := by decide +kernel
theorem r7s0 : strip grid3 3 7 2 7 0 2=5631190100571143418345/257509374721062539483938816 := by decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP3R7Data
