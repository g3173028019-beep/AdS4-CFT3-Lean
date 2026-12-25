import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
import AdS4CFT3.MellinOddKKIndividualTraceStrips
/-! Individually replayable ancestor strips for a single new τ=21 Ward source. -/
namespace AdS4CFT3.MellinOddKKTenTraceP5R4Data
open MellinOddKKTwentyOneSourceGrid (grid5 row5)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
set_option maxHeartbeats 800000000
set_option maxRecDepth 270000
theorem r0s0 : strip grid5 5 4 4 0 0 5=163085694157901022323586451/110197968684091187732152320 := by decide +kernel
theorem r0s5 : strip grid5 5 4 4 0 5 2=-39042383089018312721475/53520390851254204950904832 := by decide +kernel
theorem r0s7 : strip grid5 5 4 4 0 7 1=22729304280683/1823957849085050880 := by decide +kernel
theorem r0s8 : strip grid5 5 4 4 0 8 1=1096332237/18014398509481984 := by decide +kernel
theorem r1s0 : strip grid5 5 4 4 1 0 5=903295249882972513511419679/282382294752983668563640320 := by decide +kernel
theorem r1s5 : strip grid5 5 4 4 1 5 2=-26144740106700956855/32719113474758412337152 := by decide +kernel
theorem r1s7 : strip grid5 5 4 4 1 7 1=-57644423837/455989462271262720 := by decide +kernel
theorem r2s0 : strip grid5 5 4 4 2 0 5=617376764848603968548606081/220771612261423595422482432 := by decide +kernel
theorem r2s5 : strip grid5 5 4 4 2 5 2=57584516229978292751/1494467615468695049994240 := by decide +kernel
theorem r3s0 : strip grid5 5 4 4 3 0 5=40641869158022364317409773/35297786844122958570455040 := by decide +kernel
theorem r3s5 : strip grid5 5 4 4 3 5 1=-1102502468529/16127812478078812160 := by decide +kernel
theorem r4s0 : strip grid5 5 4 4 4 0 4=67030524456081912862871/360181498409417944596480 := by decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP5R4Data
