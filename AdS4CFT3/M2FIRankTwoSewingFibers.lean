import AdS4CFT3.M2FIRankTwoClosedColorFlow
import Mathlib.Data.Fintype.BigOperators
/-! # Fiber decomposition of Wick permutations for actual two-color traces
A matching is an equivalence of slots that sends each left oriented
edge to a right edge of reversed orientation. It is exactly a product
of independent bijections of the four edge-color fibers. This separates
nonplanar combinatorics from the oscillatory FI average; no planar,
large-N, or independent-trace hypothesis is made. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2FIRankTwoColorFlow
open Finset
variable {ι κ:Type*} [Fintype ι][Fintype κ][DecidableEq κ]

abbrev Fiber (f:ι→κ)(k:κ):={i:ι // f i=k}
abbrev Match (f g:ι→κ):={p:Equiv.Perm ι // ∀i:ι,f i=g (p i)}

def sewnFiber {f g:ι→κ}(p:Match f g)(k:κ):Fiber f k≃Fiber g k where
  toFun i:=⟨p.val i.val,(p.property i.val).symm.trans i.property⟩
  invFun j:=⟨p.val.symm j.val,by rw [p.property,Equiv.apply_symm_apply,j.property]⟩
  left_inv i:=Subtype.ext (p.val.symm_apply_apply _)
  right_inv i:=Subtype.ext (p.val.apply_symm_apply _)

def assembled {f g:ι→κ}(q:∀k:κ,Fiber f k≃Fiber g k):Match f g:=
  ⟨{toFun:=fun i=>(q (f i) ⟨i,rfl⟩).val
    invFun:=fun i=>((q (g i)).symm ⟨i,rfl⟩).val
    left_inv:=by
      intro i;let z:=q (f i) ⟨i,rfl⟩
      change ((q (g z.val)).symm ⟨z.val,rfl⟩).val=i
      have gen (j:ι)(b:κ)(e:g j=b):
          ((q (g j)).symm ⟨j,rfl⟩).val=((q b).symm ⟨j,e⟩).val:=by subst b;rfl
      rw [gen z.val (f i) z.property]
      exact congrArg Subtype.val ((q (f i)).symm_apply_apply ⟨i,rfl⟩)
    right_inv:=by
      intro i;let z:=(q (g i)).symm ⟨i,rfl⟩
      change (q (f z.val) ⟨z.val,rfl⟩).val=i
      have gen (j:ι)(b:κ)(e:f j=b):
          (q (f j) ⟨j,rfl⟩).val=(q b ⟨j,e⟩).val:=by subst b;rfl
      rw [gen z.val (g i) z.property]
      exact congrArg Subtype.val ((q (g i)).apply_symm_apply ⟨i,rfl⟩)},
   fun i=>(q (f i) ⟨i,rfl⟩).property.symm⟩

def wickFiberEquiv (f g:ι→κ):Match f g≃∀k:κ,Fiber f k≃Fiber g k where
  toFun p:=sewnFiber p
  invFun q:=assembled q
  left_inv p:=by apply Subtype.ext;ext i;rfl
  right_inv q:=by
    funext k;ext i
    change (q (f i.val) ⟨i.val,rfl⟩).val=(q k i).val
    rcases i with ⟨i,rfl⟩;rfl

def inventory (f:ι→κ)(k:κ):ℕ:=Fintype.card (Fiber f k)
def wickFactor (v:κ→ℕ):ℕ:=∏k:κ,(v k).factorial

theorem fiber_choice_card (f g:ι→κ)(k:κ):
    Fintype.card (Fiber f k≃Fiber g k)=
      if inventory f k=inventory g k then (inventory f k).factorial else 0:=by
  split_ifs with e
  · obtain ⟨equiv⟩:=Fintype.card_eq.mp e
    exact Fintype.card_equiv equiv
  · apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun z=>e (Fintype.card_congr z)⟩

/-- Exact number of physical Wick bijections, including crossings. -/
theorem exact_wick_factor (f g:ι→κ):
    Fintype.card (Match f g)=if inventory f=inventory g then wickFactor (inventory f) else 0:=by
  rw [Fintype.card_congr (wickFiberEquiv f g),Fintype.card_pi]
  simp_rw [fiber_choice_card]
  split_ifs with e
  · rw [e];simp [wickFactor]
  · have bad:∃k:κ,inventory f k≠inventory g k:=by
      by_contra! point;exact e (funext point)
    obtain ⟨k,h⟩:=bad
    exact Finset.prod_eq_zero (mem_univ k) (if_neg h)

theorem natural_wick_factor (f g:ι→κ):
    Nat.card (Match f g)=if inventory f=inventory g then wickFactor (inventory f) else 0:=
  Nat.card_eq_fintype_card.trans (exact_wick_factor f g)

variable {n:ℕ}
abbrev EdgeColor:=Bool×Bool
def leftEdge (s:Equiv.Perm (Fin n))(w:Word n)(i:Fin n):EdgeColor:=(w i,w (s i))
def rightEdge (s:Equiv.Perm (Fin n))(w:Word n)(i:Fin n):EdgeColor:=(w (s i),w i)

theorem inventory_flow (s:Equiv.Perm (Fin n))(w:Word n)(a b:Bool):
    inventory (leftEdge s w) (a,b)=flow s w a b:=by
  rw [inventory,Fintype.card_subtype,Finset.card_filter]
  unfold flow;apply Finset.sum_congr rfl;intro i _
  simp only [leftEdge,Prod.mk.injEq,flag]

theorem reverse_inventory (s:Equiv.Perm (Fin n))(w:Word n):
    inventory (rightEdge s w)=inventory (leftEdge s w):=by
  funext ⟨a,b⟩
  have reverse:inventory (rightEdge s w) (a,b)=inventory (leftEdge s w) (b,a):=by
    unfold inventory;apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun i=>by simp [rightEdge,leftEdge,and_comm])
  rw [reverse,inventory_flow,inventory_flow]
  cases a <;>cases b
  · rfl
  · exact color_conservation s w
  · exact (color_conservation s w).symm
  · rfl

theorem actual_pairing_multiplicity (s t:Equiv.Perm (Fin n))(x y:Word n):
    Fintype.card (Match (leftEdge s x) (rightEdge t y))=
      if inventory (leftEdge s x)=inventory (leftEdge t y) then wickFactor (inventory (leftEdge s x)) else 0:=by
  rw [←Nat.card_eq_fintype_card]
  calc _=if inventory (leftEdge s x)=inventory (rightEdge t y) then wickFactor (inventory (leftEdge s x)) else 0:=
          natural_wick_factor (leftEdge s x) (rightEdge t y)
       _=_:=by rw [reverse_inventory]

#print axioms exact_wick_factor
#print axioms actual_pairing_multiplicity
end AdS4CFT3.M2FIRankTwoColorFlow
