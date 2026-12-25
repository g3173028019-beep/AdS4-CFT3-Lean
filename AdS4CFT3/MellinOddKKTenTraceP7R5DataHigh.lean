import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
import AdS4CFT3.MellinOddKKCachedLegContraction
import AdS4CFT3.MellinOddKKWardV11J12D5Certified
import AdS4CFT3.MellinOddKKWardV11J14D5Certified
import AdS4CFT3.MellinOddKKWardV13J12D4Certified
/-! A bounded collection of physical ancestral strips, separated from the longer angular bank. -/
namespace AdS4CFT3.MellinOddKKTenTraceP7R5DataHigh
open MellinOddKKIndividualTraceStrips (strip product)
open MellinOddKKTwentyOneSourceGrid (grid7)
open MellinOddKKTriangularReplay (addTerms)
set_option maxHeartbeats 800000000
set_option maxRecDepth 270000
theorem r0s6 : strip grid7 7 5 2 0 6 1=-197420287625/12560820835713024 := by
  simp only [strip,product,addTerms,Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd,Nat.zero_add,Nat.add_zero,zero_add]
  rw [MellinOddKKWardV11J12D5Certified.use 7 0 4 (by decide)]
  decide +kernel
theorem r0s7 : strip grid7 7 5 2 0 7 1=-1831294465/6016527627190272 := by
  simp only [strip,product,addTerms,Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd,Nat.zero_add,Nat.add_zero,zero_add]
  rw [MellinOddKKWardV11J14D5Certified.use 7 0 4 (by decide)]
  decide +kernel
theorem r1s6 : strip grid7 7 5 2 1 6 1=3751639375/2691604464795648 := by
  simp only [strip,product,addTerms,Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd,Nat.zero_add,Nat.add_zero,zero_add]
  rw [MellinOddKKWardV13J12D4Certified.use 7 1 4 (by decide)]
  decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP7R5DataHigh
