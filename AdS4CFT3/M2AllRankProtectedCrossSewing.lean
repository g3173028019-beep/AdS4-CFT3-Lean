import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic
/-!
# Exact opposite-null bipartite Wick sewing inventory
On two null-polarized sites every nonzero contraction must cross
between the two sets of slots. A fixed-point-free involution
with that cross property is exactly a bijection of the left
slots with the right slots. This is the physical n! count of all
cross contractions, and does not discard disconnected diagrams.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2AllRankTraceGram
open Finset

abbrev NullSlots (n:ℕ):=Fin n⊕Fin n

def crossPartner {n:ℕ} (p:Equiv.Perm (Fin n)):NullSlots n→NullSlots n
  | Sum.inl i=>Sum.inr (p i)
  | Sum.inr j=>Sum.inl (p.symm j)

def crossSewing {n:ℕ} (p:Equiv.Perm (Fin n)):Equiv.Perm (NullSlots n):=
  ⟨crossPartner p,crossPartner p,
    fun x=>by cases x <;> simp [crossPartner],
    fun x=>by cases x <;> simp [crossPartner]⟩

@[simp] lemma cross_sewing_left {n:ℕ} (p:Equiv.Perm (Fin n)) (i:Fin n):
    crossSewing p (Sum.inl i)=Sum.inr (p i):=rfl
@[simp] lemma cross_sewing_right {n:ℕ} (p:Equiv.Perm (Fin n)) (j:Fin n):
    crossSewing p (Sum.inr j)=Sum.inl (p.symm j):=rfl

def nullSite {n:ℕ}:NullSlots n→Fin 2
  | Sum.inl _=>0
  | Sum.inr _=>1

def CrossMatch {n:ℕ} (m:Equiv.Perm (NullSlots n)):Prop:=
  (∀i,m (m i)=i)∧∀i,nullSite (m i)≠nullSite i

lemma crossSewing_cross {n:ℕ} (p:Equiv.Perm (Fin n)):CrossMatch (crossSewing p):=by
  constructor
  · intro i
    cases i <;>simp
  · intro i
    cases i <;>norm_num [nullSite]

def crossLeft {n:ℕ} (m:Equiv.Perm (NullSlots n)) (i:Fin n):Fin n:=
  match m (Sum.inl i) with
  | Sum.inl _=>i
  | Sum.inr j=>j

def crossRight {n:ℕ} (m:Equiv.Perm (NullSlots n)) (j:Fin n):Fin n:=
  match m (Sum.inr j) with
  | Sum.inl i=>i
  | Sum.inr _=>j

lemma cross_left_spec {n:ℕ} {m:Equiv.Perm (NullSlots n)} (H:CrossMatch m) (i:Fin n):
    m (Sum.inl i)=Sum.inr (crossLeft m i):=by
  rcases E:m (Sum.inl i) with j|j
  · have N:=H.2 (Sum.inl i)
    rw [E] at N
    exact False.elim (N rfl)
  · simp [crossLeft,E]

lemma cross_right_spec {n:ℕ} {m:Equiv.Perm (NullSlots n)} (H:CrossMatch m) (j:Fin n):
    m (Sum.inr j)=Sum.inl (crossRight m j):=by
  rcases E:m (Sum.inr j) with i|i
  · simp [crossRight,E]
  · have N:=H.2 (Sum.inr j)
    rw [E] at N
    exact False.elim (N rfl)

def crossUnsew {n:ℕ} (m:Equiv.Perm (NullSlots n)) (H:CrossMatch m):Equiv.Perm (Fin n):=
  ⟨crossLeft m,crossRight m,fun i=>by
    have E:=H.1 (Sum.inl i)
    rw [cross_left_spec H i,cross_right_spec H] at E
    exact Sum.inl.inj E,
    fun j=>by
      have E:=H.1 (Sum.inr j)
      rw [cross_right_spec H j,cross_left_spec H] at E
      exact Sum.inr.inj E⟩

def crossSewingEquiv (n:ℕ):Equiv.Perm (Fin n)≃{m:Equiv.Perm (NullSlots n)//CrossMatch m}:=
  ⟨fun p=>⟨crossSewing p,crossSewing_cross p⟩,
    fun m=>crossUnsew m.1 m.2,
    fun p=>by ext i;simp [crossUnsew,crossLeft],
    fun m=>by
      apply Subtype.ext
      ext u
      cases u with
      | inl i=>exact (cross_left_spec m.2 i).symm
      | inr j=>exact (cross_right_spec m.2 j).symm⟩

theorem all_cross_sewing_count (n:ℕ):
    Fintype.card {m:Equiv.Perm (NullSlots n)//CrossMatch m}=n.factorial:=by
  rw [←Fintype.card_congr (crossSewingEquiv n),Fintype.card_perm,Fintype.card_fin]

def nullPerm {n:ℕ} (s t:Equiv.Perm (Fin n)):Equiv.Perm (NullSlots n):=
  Equiv.sumCongr s t.symm

def nullColoring {N n:ℕ} (u v:Fin n→Fin N):NullSlots n→Fin N:=Sum.elim u v

theorem cross_sewing_compatible {n N:ℕ} (s t p:Equiv.Perm (Fin n)) (u v:Fin n→Fin N):
    (∀i:NullSlots n,
      nullColoring u v i=nullColoring u v (nullPerm s t (crossSewing p i))∧
      nullColoring u v (nullPerm s t i)=nullColoring u v (crossSewing p i))↔
      ∀i:Fin n,(u i,u (s i))=(v (t.symm (p i)),v (p i)):=by
  constructor
  · intro H i
    exact Prod.ext (H (Sum.inl i)).1 (H (Sum.inl i)).2
  · intro H j
    cases j with
    | inl i=>exact ⟨congrArg Prod.fst (H i),congrArg Prod.snd (H i)⟩
    | inr i=>
      have E:=congrFun (funext H) (p.symm i)
      change (u (p.symm i),u (s (p.symm i)))=
        (v (t.symm (p (p.symm i))),v (p (p.symm i))) at E
      rw [p.apply_symm_apply] at E
      exact ⟨(congrArg Prod.snd E).symm,(congrArg Prod.fst E).symm⟩

end AdS4CFT3.M2AllRankTraceGram
