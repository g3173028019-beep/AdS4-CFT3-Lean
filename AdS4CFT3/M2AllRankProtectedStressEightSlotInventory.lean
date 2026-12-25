import AdS4CFT3.M2AllRankProtectedStressEightSlotComplete2
import AdS4CFT3.M2AllRankProtectedStressEightSlotComplete3
import AdS4CFT3.M2AllRankProtectedStressEightSlotComplete4
import AdS4CFT3.M2AllRankProtectedStressEightSlotComplete5
import AdS4CFT3.M2AllRankProtectedStressEightSlotComplete6
import AdS4CFT3.M2AllRankProtectedStressEightSlotComplete7
import AdS4CFT3.M2AllRankProtectedStressEightSlotTableFacts
import AdS4CFT3.M2AllRankProtectedStressEightSlotTableInjective
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2AllRankProtectedStressEightSlot
open M2FIRankTwo.Ordered Finset

theorem table_complete (m:CrossSewing): ∃k:Fin 60, ∀i:Fin 8,m.val.val i=row k i:=by
  generalize h : m.val.val 0=j
  fin_cases j
  · exact (m.property 0 (by rw [h];rfl)).elim
  · exact (m.property 0 (by rw [h];rfl)).elim
  · exact complete_first2 m h
  · exact complete_first3 m h
  · exact complete_first4 m h
  · exact complete_first5 m h
  · exact complete_first6 m h
  · exact complete_first7 m h

def sewingOfRow (k:Fin 60):Sewing 8:=
  ⟨⟨row k,row k,row_involution k,row_involution k⟩,row_involution k,
    fun i h=>row_cross k i (congrArg site h)⟩

def crossOfRow (k:Fin 60):CrossSewing:=⟨sewingOfRow k,row_cross k⟩

def canonicalSewing (c:Fin 6):Sewing 8:=
  ⟨⟨canonicalRow c,canonicalRow c,canonical_involution c,canonical_involution c⟩,
    canonical_involution c,fun i h=>canonical_cross c i (congrArg site h)⟩

def localPerm (k:Fin 60):Equiv.Perm (Fin 8):=
  ⟨slotSwap k,slotSwap k,swap_involution k,swap_involution k⟩

theorem actual_pairing_inventory : Function.Bijective crossOfRow:=by
  constructor
  · intro a b h
    apply row_injective
    funext i
    exact congrArg (fun m:CrossSewing=>m.val.val i) h
  · intro m
    obtain ⟨k,H⟩:=table_complete m
    refine ⟨k,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact (H i).symm

def actualPairings : Fin 60 ≃ CrossSewing := Equiv.ofBijective _ actual_pairing_inventory

theorem actual_sixty : Fintype.card CrossSewing=60:=by
  rw [←Fintype.card_congr actualPairings];simp

end AdS4CFT3.M2AllRankProtectedStressEightSlot
