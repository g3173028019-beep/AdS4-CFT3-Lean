import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
import AdS4CFT3.MellinOddKKCachedLegContraction
import AdS4CFT3.MellinOddKKWardV11J12D6Certified
import AdS4CFT3.MellinOddKKWardV11J14D6Certified
import AdS4CFT3.MellinOddKKWardV13J12D5Certified
/-! A bounded collection of physical ancestral strips, separated from the longer angular bank. -/
namespace AdS4CFT3.MellinOddKKTenTraceP7R6DataHigh
open MellinOddKKIndividualTraceStrips (strip product)
open MellinOddKKTwentyOneSourceGrid (grid7)
open MellinOddKKTriangularReplay (addTerms)
set_option maxHeartbeats 800000000
set_option maxRecDepth 270000
theorem r0s6 : strip grid7 7 6 1 0 6 1=-16450104275/40822667716067328 := by
  simp only [strip,product,addTerms,Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd,Nat.zero_add,Nat.add_zero,zero_add]
  rw [MellinOddKKWardV11J12D6Certified.use 7 0 2 (by decide)]
  decide +kernel
theorem r0s7 : strip grid7 7 6 1 0 7 1=1831294465/25570242415558656 := by
  simp only [strip,product,addTerms,Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd,Nat.zero_add,Nat.add_zero,zero_add]
  rw [MellinOddKKWardV11J14D6Certified.use 7 0 2 (by decide)]
  decide +kernel
theorem r1s6 : strip grid7 7 6 1 1 6 1=-150065575/336450558099456 := by
  simp only [strip,product,addTerms,Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd,Nat.zero_add,Nat.add_zero,zero_add]
  rw [MellinOddKKWardV13J12D5Certified.use 7 1 2 (by decide)]
  decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP7R6DataHigh
