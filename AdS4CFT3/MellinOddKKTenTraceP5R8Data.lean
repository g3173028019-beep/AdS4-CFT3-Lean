import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
import AdS4CFT3.MellinOddKKIndividualTraceStrips
/-! Individually replayable ancestor strips for a single new τ=21 Ward source. -/
namespace AdS4CFT3.MellinOddKKTenTraceP5R8Data
open MellinOddKKTwentyOneSourceGrid (grid5 row5)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
set_option maxHeartbeats 800000000
set_option maxRecDepth 270000
theorem r0s0 : strip grid5 5 8 0 0 0 5=60889350704828632787154461/1247431957041879032921063424000 := by decide +kernel
theorem r0s5 : strip grid5 5 8 0 0 5 2=-5259370081914046431/20744271390210295318183936 := by decide +kernel
theorem r0s7 : strip grid5 5 8 0 0 7 1=-245465578787/69039654522008371200 := by decide +kernel
theorem r0s8 : strip grid5 5 8 0 0 8 1=6809517/45458208738770944 := by decide +kernel
theorem r1s0 : strip grid5 5 8 0 1 0 5=246433544850647329817680457/1598272194959907510930112512000 := by decide +kernel
theorem r1s5 : strip grid5 5 8 0 1 5 2=-2861539232687496557/12117446989954571544035328 := by decide +kernel
theorem r1s7 : strip grid5 5 8 0 1 7 1=-484406923/507644518544179200 := by decide +kernel
theorem r2s0 : strip grid5 5 8 0 2 0 5=275583939784173086320414356661/1168336974515692390489912246272000 := by decide +kernel
theorem r2s5 : strip grid5 5 8 0 2 5 2=-17266956739251138479/212874068742445175773593600 := by decide +kernel
theorem r3s0 : strip grid5 5 8 0 3 0 5=1916477707204789802923942063/8590713047909502871249354752000 := by decide +kernel
theorem r3s5 : strip grid5 5 8 0 3 5 1=-701592479973/69614190579207372800 := by decide +kernel
theorem r4s0 : strip grid5 5 8 0 4 0 5=41040172728809853412107002233/292084243628923097622478061568000 := by decide +kernel
theorem r5s0 : strip grid5 5 8 0 5 0 4=47439784786920984630949/794652766012981530486374400 := by decide +kernel
theorem r6s0 : strip grid5 5 8 0 6 0 3=201644246314953418794377/12165054689581445651890176000 := by decide +kernel
theorem r7s0 : strip grid5 5 8 0 7 0 2=3760658566744684927/1376137408323692947046400 := by decide +kernel
theorem r8s0 : strip grid5 5 8 0 8 0 0=0 := by decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP5R8Data
