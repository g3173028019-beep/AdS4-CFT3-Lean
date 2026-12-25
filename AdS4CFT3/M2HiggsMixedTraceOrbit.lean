import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic
/-! # Mixed trace generators of the finite-rank k=1 Higgs eigenvalue symbols
The complex coordinates on the chosen Higgs slice of N branes are
paired (x_i,y_i), acted upon by a *simultaneous* Weyl permutation.
Distinct-brane monomial sums are constructed from single-brane
mixed traces by separating a new distinct brane from every collision.
Neither diagonal node has been independently permuted. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2HiggsMixedTrace
open Finset MvPolynomial
abbrev Weight:=ℕ×ℕ
abbrev Coordinate (N:ℕ):=Fin N×Bool
abbrev Functions (N:ℕ):=MvPolynomial (Coordinate N) ℂ
variable {N m:ℕ}

def particle (i:Fin N)(w:Weight):Functions N:=X (i,false)^w.1*X (i,true)^w.2
def mixedTrace (N:ℕ)(a:Weight):Functions N:=∑i:Fin N,particle i a
def traceAlgebra (N:ℕ):Subalgebra ℂ (Functions N):=Algebra.adjoin ℂ (Set.range (mixedTrace N))
theorem primitive_member (N:ℕ)(a:Weight):mixedTrace N a∈traceAlgebra N:=
  Algebra.subset_adjoin (Set.mem_range_self _)
theorem join_weight (i:Fin N)(a b:Weight):particle i (a+b)=particle i a*particle i b:=by
  simp only [particle,Prod.fst_add,Prod.snd_add,pow_add];ring

def block (w:Fin m→Weight)(e:Fin m↪Fin N):Functions N:=∏j,particle (e j) (w j)
def spread (N:ℕ){m:ℕ}(w:Fin m→Weight):Functions N:=∑e:Fin m↪Fin N,block w e

def extendWeight (w:Fin m→Weight)(a:Weight)(j:Fin m):Fin m→Weight:=Function.update w j (a+w j)

theorem merged_particle_product (w:Fin m→Weight)(e:Fin m↪Fin N)(a:Weight)(j:Fin m):
    block (extendWeight w a j) e=particle (e j) a*block w e:=by
  have term (i:Fin m):particle (e i) (extendWeight w a j i)=
      (if i=j then particle (e j) a else 1)*particle (e i) (w i):=by
    by_cases h:i=j
    · subst i;simp [extendWeight,join_weight]
    · simp [extendWeight,Function.update_of_ne h,h]
  simp only [block,term,Finset.prod_mul_distrib];simp

theorem available_slots (e:Fin m↪Fin N)(a:Weight):
    mixedTrace N a=(∑i:{i:Fin N//i∉Set.range e},particle i.val a)+
      ∑j:Fin m,particle (e j) a:=by
  letI :Fintype (Set.range e):=Subtype.fintype (fun i:Fin N=>i∈Set.range e)
  let r:=Equiv.ofInjective e e.injective
  have s:(∑i:↥(Set.range e),particle i.val a)=∑j:Fin m,particle (e j) a:=by
    exact (Equiv.sum_comp r (fun i=>particle i.val a)).symm
  rw [←s,add_comm]
  exact (Fintype.sum_subtype_add_sum_subtype (fun i:Fin N=>i∈Set.range e) (fun i=>particle i a)).symm

theorem fresh_slot_sum (w:Fin (m+1)→Weight):
    spread N w=∑e:Fin m↪Fin N,(∑i:{i:Fin N//i∉Set.range e},particle i.val (w 0))*
      block (fun j=>w j.succ) e:=by
  let E:=Equiv.embeddingFinSucc m (Fin N)
  unfold spread
  rw [←E.symm.sum_comp (block w),Fintype.sum_sigma]
  apply Finset.sum_congr rfl;intro e _
  rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro b _
  unfold block
  rw [Fin.prod_univ_succ]
  simp only [E,Equiv.coe_embeddingFinSucc_symm,Fin.cons_zero,Fin.cons_succ]

/-- Multiplication by a one-particle trace is triangular with respect
to the number of occupied distinct brane labels. Repeated rows occur
with the correct multiplicity because each collision position is used. -/
theorem trace_collision (w:Fin (m+1)→Weight):
    mixedTrace N (w 0)*spread N (fun i=>w i.succ)=
      spread N w+∑j:Fin m,spread N (extendWeight (fun i=>w i.succ) (w 0) j):=by
  rw [fresh_slot_sum,spread,Finset.mul_sum]
  have split (e:Fin m↪Fin N):mixedTrace N (w 0)*block (fun i=>w i.succ) e=
      (∑i:{i:Fin N//i∉Set.range e},particle i.val (w 0))*block (fun i=>w i.succ) e+
      ∑j:Fin m,block (extendWeight (fun i=>w i.succ) (w 0) j) e:=by
    rw [available_slots e,add_mul];simp only [Finset.sum_mul,merged_particle_product]
  rw [Finset.sum_congr rfl (fun e _=>split e),Finset.sum_add_distrib]
  congr 1;exact Finset.sum_comm

theorem spread_in_trace_algebra (N m:ℕ)(w:Fin m→Weight):spread N w∈traceAlgebra N:=by
  induction m with
  | zero=>simp [spread,block]
  | succ m ih=>
    have h:=trace_collision (N:=N) w
    rw [show spread N w=mixedTrace N (w 0)*spread N (fun i=>w i.succ)-
        ∑j:Fin m,spread N (extendWeight (fun i=>w i.succ) (w 0) j) by rw [h];abel]
    exact (traceAlgebra N).sub_mem ((traceAlgebra N).mul_mem (primitive_member _ _) (ih _))
      ((traceAlgebra N).sum_mem fun j _=>ih _)

#print axioms trace_collision
#print axioms spread_in_trace_algebra
end AdS4CFT3.M2HiggsMixedTrace

