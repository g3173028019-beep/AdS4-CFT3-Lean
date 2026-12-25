import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
import AdS4CFT3.MellinOddKKIndividualTraceStrips
/-! Individually replayable ancestor strips for a single new τ=21 Ward source. -/
namespace AdS4CFT3.MellinOddKKTenTraceP3R8Data
open MellinOddKKTwentyOneSourceGrid (grid3 row3)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
set_option maxHeartbeats 800000000
set_option maxRecDepth 270000
theorem r0s0 : strip grid3 3 8 1 0 0 5=5746756720238543139032479/16983081230913939046492274688 := by decide +kernel
theorem r0s5 : strip grid3 3 8 1 0 5 2=-6402021385714399323075/2717017127201497284465393664 := by decide +kernel
theorem r0s7 : strip grid3 3 8 1 0 7 1=993798961155/539909537727684542464 := by decide +kernel
theorem r0s8 : strip grid3 3 8 1 0 8 1=-228571215873/58186507185626808320 := by decide +kernel
theorem r0s9 : strip grid3 3 8 1 0 9 1=431475759/1261007895663738880 := by decide +kernel
theorem r1s0 : strip grid3 3 8 1 1 0 5=103415942765929466465187067/124188781501058179277474758656 := by decide +kernel
theorem r1s5 : strip grid3 3 8 1 1 5 2=-1367002413405014191875/912747941169252994000093184 := by decide +kernel
theorem r1s7 : strip grid3 3 8 1 1 7 1=4344526814485/402577896590555480064 := by decide +kernel
theorem r1s8 : strip grid3 3 8 1 1 8 1=-1786363293/1497446876100689920 := by decide +kernel
theorem r2s0 : strip grid3 3 8 1 2 0 5=2682877901689156370294337205/2545870020771692675188232552448 := by decide +kernel
theorem r2s5 : strip grid3 3 8 1 2 5 2=-109062539189201840315/344674047714263368363671552 := by decide +kernel
theorem r2s7 : strip grid3 3 8 1 2 7 1=1061039124145/422215842765704527872 := by decide +kernel
theorem r3s0 : strip grid3 3 8 1 3 0 5=3352471298300959386479231245/3909728960470813751181928562688 := by decide +kernel
theorem r3s5 : strip grid3 3 8 1 3 5 2=-3985868950385652995/2240381310142711894363865088 := by decide +kernel
theorem r4s0 : strip grid3 3 8 1 4 0 5=17634213558914663635238183563/36925217960002129872273769758720 := by decide +kernel
theorem r4s5 : strip grid3 3 8 1 4 5 1=99995413103355/18534082099808170934272 := by decide +kernel
theorem r5s0 : strip grid3 3 8 1 5 0 5=447377316439864652802006697/2443580600294258594488705351680 := by decide +kernel
theorem r6s0 : strip grid3 3 8 1 6 0 4=71802395331566821154282399/1541555730263760793007523102720 := by decide +kernel
theorem r7s0 : strip grid3 3 8 1 7 0 3=7070837718763597505/992907381008401111711744 := by decide +kernel
theorem r8s0 : strip grid3 3 8 1 8 0 1=129175439645765625/260637018948443865874432 := by decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP3R8Data
