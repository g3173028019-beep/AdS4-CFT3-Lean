import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
import AdS4CFT3.MellinOddKKCachedLegContraction
import AdS4CFT3.MellinOddKKWardV11J12D7Certified
import AdS4CFT3.MellinOddKKWardV11J14D7Certified
import AdS4CFT3.MellinOddKKWardV13J12D6Certified
/-! A bounded collection of physical ancestral strips, separated from the longer angular bank. -/
namespace AdS4CFT3.MellinOddKKTenTraceP7R7DataHigh
open MellinOddKKIndividualTraceStrips (strip product)
open MellinOddKKTwentyOneSourceGrid (grid7)
open MellinOddKKTriangularReplay (addTerms)
set_option maxHeartbeats 800000000
set_option maxRecDepth 270000
theorem r0s6 : strip grid7 7 7 0 0 6 1=1986749545/30617000787050496 := by
  simp only [strip,product,addTerms,Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd,Nat.zero_add,Nat.add_zero,zero_add]
  rw [MellinOddKKWardV11J12D7Certified.use 7 0 0 (by decide)]
  decide +kernel
theorem r0s7 : strip grid7 7 7 0 0 7 1=-52322699/19177681811668992 := by
  simp only [strip,product,addTerms,Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd,Nat.zero_add,Nat.add_zero,zero_add]
  rw [MellinOddKKWardV11J14D7Certified.use 7 0 0 (by decide)]
  decide +kernel
theorem r1s6 : strip grid7 7 7 0 1 6 1=150065575/6560785882939392 := by
  simp only [strip,product,addTerms,Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd,Nat.zero_add,Nat.add_zero,zero_add]
  rw [MellinOddKKWardV13J12D6Certified.use 7 1 0 (by decide)]
  decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP7R7DataHigh
