import AdS4CFT3.M2AllRankProtectedStressEightSlotTable
/-! Every finite row certificate is checked by bounded exact finite
reduction: only 60 labeled rows on eight slots, independent of colors. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2AllRankProtectedStressEightSlot
open Finset M2FIRankTwo.Ordered
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem row_involution : ∀ k:Fin 60, ∀ i:Fin 8, row k (row k i)=i := by decide
theorem row_cross : ∀ k:Fin 60, ∀ i:Fin 8, site (row k i) ≠ site i := by decide
theorem swap_involution : ∀ k:Fin 60, ∀ i:Fin 8, slotSwap k (slotSwap k i)=i := by decide
theorem swap_site : ∀ k:Fin 60, ∀ i:Fin 8, site (slotSwap k i)=site i := by decide
theorem swap_commutes : ∀ k:Fin 60, ∀ i:Fin 8,
    flip (slotSwap k i)=slotSwap k (flip i) := by decide
theorem canonical_involution : ∀ c:Fin 6, ∀ i:Fin 8, canonicalRow c (canonicalRow c i)=i := by decide
theorem canonical_cross : ∀ c:Fin 6, ∀ i:Fin 8, site (canonicalRow c i) ≠ site i := by decide
theorem row_conjugate : ∀ k:Fin 60, ∀ i:Fin 8,
    row k (slotSwap k i)=slotSwap k (canonicalRow (shape k) i) := by decide

end AdS4CFT3.M2AllRankProtectedStressEightSlot
