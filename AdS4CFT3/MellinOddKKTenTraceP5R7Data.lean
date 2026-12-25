import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
import AdS4CFT3.MellinOddKKIndividualTraceStrips
/-! Individually replayable ancestor strips for a single new τ=21 Ward source. -/
namespace AdS4CFT3.MellinOddKKTenTraceP5R7Data
open MellinOddKKTwentyOneSourceGrid (grid5 row5)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
set_option maxHeartbeats 800000000
set_option maxRecDepth 270000
theorem r0s0 : strip grid5 5 7 1 0 0 5=6130818059721470789303237/1663242609389172043894751232 := by decide +kernel
theorem r0s5 : strip grid5 5 7 1 0 5 2=-16591782152250946125/2593033923776286914772992 := by decide +kernel
theorem r0s7 : strip grid5 5 7 1 0 7 1=212095009841/4602643634800558080 := by decide +kernel
theorem r0s8 : strip grid5 5 7 1 0 8 1=-6809517/1337006139375616 := by decide +kernel
theorem r1s0 : strip grid5 5 7 1 1 0 5=186477024573935822422013737/17048236746239013449921200128 := by decide +kernel
theorem r1s5 : strip grid5 5 7 1 1 5 2=-50994201092943791585/16156595986606095392047104 := by decide +kernel
theorem r1s7 : strip grid5 5 7 1 1 7 1=3390848461/135371871611781120 := by decide +kernel
theorem r2s0 : strip grid5 5 7 1 2 0 5=5610823761793732488497526779/366537090044138789173305802752 := by decide +kernel
theorem r2s5 : strip grid5 5 7 1 2 5 2=-862926927960935621/28383209165659356769812480 := by decide +kernel
theorem r3s0 : strip grid5 5 7 1 3 0 5=652479480875345129256431149/50907929172797054051848028160 := by decide +kernel
theorem r3s5 : strip grid5 5 7 1 3 5 1=7717517279703/55691352463365898240 := by decide +kernel
theorem r4s0 : strip grid5 5 7 1 4 0 5=26618048030288941873084615933/3894456581718974634966374154240 := by decide +kernel
theorem r5s0 : strip grid5 5 7 1 5 0 4=15094093407508209912150361/6569129532373980652020695040 := by decide +kernel
theorem r6s0 : strip grid5 5 7 1 6 0 3=29030440840140895081507/64880291677767710143414272 := by decide +kernel
theorem r7s0 : strip grid5 5 7 1 7 0 1=4803355164125/124509398956507136 := by decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP5R7Data
