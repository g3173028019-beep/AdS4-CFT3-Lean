import AdS4CFT3.M2AllRankOrderedColorLoops
/-! The literal original four stress insertions have two matrix slots at
each of four ordered sites. The trace permutation is the local transposition.
Same-site null contractions vanish before any Cartan integration. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2AllRankProtectedStressEightSlot
open Finset M2AllRankOrdered M2FIRankTwo.Ordered

def site : Fin 8 → Fin 4 := ![0,0,1,1,2,2,3,3]
def flip : Fin 8 → Fin 8 := ![1,0,3,2,5,4,7,6]
def localSwap : Equiv.Perm (Fin 8) where
  toFun := flip
  invFun := flip
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def stressNetwork : TraceNetwork 4 8 :=
  ⟨site, localSwap, by intro i; fin_cases i <;> rfl⟩

def Cross (m:Sewing 8) : Prop := ∀ i, site (m.val i) ≠ site i
abbrev CrossSewing := {m:Sewing 8 // Cross m}

theorem site_order (i j:Fin 8) (h:site i ≠ site j) :
    i < j ↔ site i < site j := by
  fin_cases i <;> fin_cases j <;> first | decide | exact (h rfl).elim

theorem null_non_cross_zero {N:ℕ} (x:Fin N→ℝ) (y:Fin 4→Spinor)
    (m:Sewing 8) (u:Coloring N 8) (h:¬Cross m) :
    topologicalGraph x stressNetwork y m u=0:=by
  unfold Cross at h
  push_neg at h
  obtain ⟨i,I⟩:=h
  rcases (exactly_one_end m i).2 with H|H
  · unfold topologicalGraph
    apply Finset.prod_eq_zero H
    change kernel x y (site i) (site (m.val i)) _ _=0
    rw [I];simp [kernel]
  · unfold topologicalGraph
    apply Finset.prod_eq_zero H
    rw [m.property.1]
    change kernel x y (site (m.val i)) (site i) _ _=0
    rw [I];simp [kernel]

end AdS4CFT3.M2AllRankProtectedStressEightSlot
