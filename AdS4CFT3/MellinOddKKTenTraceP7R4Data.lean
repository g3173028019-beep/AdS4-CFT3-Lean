import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
import AdS4CFT3.MellinOddKKIndividualTraceStrips
/-! Individually replayable ancestor strips for a single new τ=21 Ward source. -/
namespace AdS4CFT3.MellinOddKKTenTraceP7R4Data
open MellinOddKKTwentyOneSourceGrid (grid7 row7)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
set_option maxHeartbeats 800000000
set_option maxRecDepth 270000
theorem r0s0 : strip grid7 7 4 3 0 0 3=219486349479554055/83985096176041984 := by decide +kernel
theorem r0s3 : strip grid7 7 4 3 0 3 2=125239410428597859082275/4370202180700937727770624 := by decide +kernel
theorem r0s5 : strip grid7 7 4 3 0 5 1=114228946902736125/461255436873054027776 := by decide +kernel
theorem r0s6 : strip grid7 7 4 3 0 6 1=10043480766275/150729850028556288 := by decide +kernel
theorem r0s7 : strip grid7 7 4 3 0 7 1=1831294465/3799912185593856 := by decide +kernel
theorem r1s0 : strip grid7 7 4 3 1 0 3=973706582475695348645/152750518204431859712 := by decide +kernel
theorem r1s3 : strip grid7 7 4 3 1 3 2=771173285214066966375/19856159527698681561088 := by decide +kernel
theorem r1s5 : strip grid7 7 4 3 1 5 1=-14438494885275/51571493389205504 := by decide +kernel
theorem r1s6 : strip grid7 7 4 3 1 6 1=-750327875/474989023199232 := by decide +kernel
theorem r2s0 : strip grid7 7 4 3 2 0 3=29668886457386187631525/4840282045602934554624 := by decide +kernel
theorem r2s3 : strip grid7 7 4 3 2 3 2=153208935478131584421/13116951486077473914880 := by decide +kernel
theorem r2s5 : strip grid7 7 4 3 2 5 1=202082555565/83589271990042624 := by decide +kernel
theorem r3s0 : strip grid7 7 4 3 3 0 3=70460926486389784165/25879220026370686976 := by decide +kernel
theorem r3s3 : strip grid7 7 4 3 3 3 2=-65409025956172857/102562807477782446080 := by decide +kernel
theorem r4s0 : strip grid7 7 4 3 4 0 3=286929610861508704897685/613395742870044615376896 := by decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP7R4Data
