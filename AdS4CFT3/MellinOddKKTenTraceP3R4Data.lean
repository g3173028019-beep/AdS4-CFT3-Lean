import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
import AdS4CFT3.MellinOddKKIndividualTraceStrips
/-! Individually replayable ancestor strips for a single new τ=21 Ward source. -/
namespace AdS4CFT3.MellinOddKKTenTraceP3R4Data
open MellinOddKKTwentyOneSourceGrid (grid3 row3)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
set_option maxHeartbeats 800000000
set_option maxRecDepth 270000
theorem r0s0 : strip grid3 3 4 5 0 0 5=1533559126974711304023/2937643993738246094848 := by decide +kernel
theorem r0s5 : strip grid3 3 4 5 0 5 2=-563756514960127374193671/289666386002559756182487040 := by decide +kernel
theorem r0s7 : strip grid3 3 4 5 0 7 1=15563812425770781887/304890091893280682803200 := by decide +kernel
theorem r0s8 : strip grid3 3 4 5 0 8 1=24320406531421/13835058055282163712 := by decide +kernel
theorem r0s9 : strip grid3 3 4 5 0 9 1=29771827371/4611686018427387904 := by decide +kernel
theorem r1s0 : strip grid3 3 4 5 1 0 5=12690105203248749669019/13586603471039388188672 := by decide +kernel
theorem r1s5 : strip grid3 3 4 5 1 5 2=-6924050529548296381435/8982443219790915516235776 := by decide +kernel
theorem r1s7 : strip grid3 3 4 5 1 7 1=-2428695267987989/957213079199834701824 := by decide +kernel
theorem r1s8 : strip grid3 3 4 5 1 8 1=-13695451913/1729382256910270464 := by decide +kernel
theorem r2s0 : strip grid3 3 4 5 2 0 5=690567539263213275406711/971442148179316255490048 := by decide +kernel
theorem r2s5 : strip grid3 3 4 5 2 5 2=1106304711937485517948249/12126298346717735946918297600 := by decide +kernel
theorem r2s7 : strip grid3 3 4 5 2 7 1=4880779971067/1003906400136412004352 := by decide +kernel
theorem r3s0 : strip grid3 3 4 5 3 0 5=4112005582004231037405/15631525932241745084416 := by decide +kernel
theorem r3s5 : strip grid3 3 4 5 3 5 2=-3877992298570684217/4949509529272545284456448 := by decide +kernel
theorem r4s0 : strip grid3 3 4 5 4 0 5=388611954368430425831255/9957282018837991618772992 := by decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP3R4Data
