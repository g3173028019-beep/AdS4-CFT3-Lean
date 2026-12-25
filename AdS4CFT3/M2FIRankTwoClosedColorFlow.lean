import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic
/-! # All two-color closed Gaussian words at real FI
Cycles of the successor permutation specify the complete collection of
matrix traces on one side of a two-point function. Conservation of each
color on closed cycles forces equally many 0→1 and 1→0 propagators.
Consequently *every* accepted pairing depends only on a power of sech²
of the relative eigenvalue, not on the orientation of the time circle. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2FIRankTwoColorFlow
open Finset Real
abbrev Word (n:ℕ):=Fin n→Bool
abbrev Sewing (n:ℕ):=Word n×Word n×Equiv.Perm (Fin n)
variable {n:ℕ}
def flag (P:Prop)[Decidable P]:ℕ:=if P then 1 else 0
def flow (s:Equiv.Perm (Fin n))(w:Word n)(a b:Bool):ℕ:=
  ∑i:Fin n,flag (w i=a∧w (s i)=b)

theorem local_balance (a b:Bool):flag (b=true)+flag (a=true∧b=false)=
    flag (a=true)+flag (a=false∧b=true):=by cases a <;>cases b <;>decide

theorem color_conservation (s:Equiv.Perm (Fin n))(w:Word n):
    flow s w true false=flow s w false true:=by
  have e: (∑i:Fin n,flag (w (s i)=true)) + flow s w true false =
      (∑i:Fin n,flag (w i=true)) + flow s w false true:=by
    unfold flow;rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _=>local_balance _ _)
  rw [Equiv.sum_comp s (fun i=>flag (w i=true))] at e
  exact Nat.add_left_cancel e

theorem crossing_bound (s:Equiv.Perm (Fin n))(w:Word n):2*flow s w false true≤n:=by
  have e:flow s w false true+flow s w true false≤∑_i:Fin n,1:=by
    unfold flow;rw [←Finset.sum_add_distrib]
    apply Finset.sum_le_sum;intro i _
    cases h:w i <;>cases k:w (s i) <;>simp [h,k,flag]
  rw [color_conservation] at e;simp at e;omega

def oriented (h:ℝ)(a b:Bool):ℝ:=if a=b then 1 else if a=false then 1+h else 1-h

theorem elementary_power (h:ℝ)(a b:Bool):oriented h a b=
    (1+h)^flag (a=false∧b=true)*(1-h)^flag (a=true∧b=false):=by
  cases a <;>cases b <;>simp [oriented,flag]

theorem closed_word_weight (s:Equiv.Perm (Fin n))(w:Word n)(h:ℝ):
    (∏i:Fin n,oriented h (w i) (w (s i)))=(1-h^2)^flow s w false true:=by
  simp_rw [elementary_power]
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum]
  change (1+h)^(flow s w false true)*(1-h)^(flow s w true false)=_
  rw [color_conservation,←mul_pow];congr 1;ring

def allowed (s t:Equiv.Perm (Fin n)):Finset (Sewing n):=univ.filter (fun u=>
  ∀i:Fin n,u.1 i=u.2.1 (t (u.2.2 i)) ∧ u.1 (s i)=u.2.1 (u.2.2 i))

theorem constant_color_sews (s t:Equiv.Perm (Fin n))(a:Bool)(p:Equiv.Perm (Fin n)):
    ((fun _=>a),(fun _=>a),p)∈allowed s t:=mem_filter.mpr ⟨mem_univ _,fun _=>⟨rfl,rfl⟩⟩

/-- Both independent color sums and every one of the n! slot pairings
are kept. There are no self-contractions at a null polarized insertion. -/
def pairedWords (s t:Equiv.Perm (Fin n))(h:ℝ):ℝ:=
  ∑u∈allowed s t,∏i:Fin n,oriented h (u.1 i) (u.1 (s i))

def multiplicity (s t:Equiv.Perm (Fin n))(m:ℕ):ℕ:=
  ((allowed s t).filter (fun u=>flow s u.1 false true=m)).card

theorem grouped_gaussian_terms (s t:Equiv.Perm (Fin n))(h:ℝ):
    pairedWords s t h=∑m∈range (n/2+1),(multiplicity s t m:ℝ)*(1-h^2)^m:=by
  unfold pairedWords;simp_rw [closed_word_weight]
  have term (m:ℕ): (multiplicity s t m:ℝ)*(1-h^2)^m=
      ∑u∈allowed s t,if flow s u.1 false true=m then (1-h^2)^m else 0:=by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul];rfl
  simp_rw [term];rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro u _
  rw [Finset.sum_eq_single (flow s u.1 false true)]
  · simp
  · intro m hm ne;rw [if_neg (Ne.symm ne)]
  · intro bad;have bound:=crossing_bound s u.1
    exact False.elim (bad (mem_range.mpr (by omega)))

theorem has_constant_contractions (s t:Equiv.Perm (Fin n)):
    0<multiplicity s t 0:=by
  apply Finset.card_pos.mpr
  refine ⟨((fun _=>false),(fun _=>false),1),mem_filter.mpr ⟨constant_color_sews s t _ _,?_⟩⟩
  simp [flow,flag]

theorem time_reversal (s t:Equiv.Perm (Fin n))(h:ℝ):
    pairedWords s t (-h)=pairedWords s t h:=by simp only [grouped_gaussian_terms,neg_sq]

#print axioms color_conservation
#print axioms grouped_gaussian_terms
end AdS4CFT3.M2FIRankTwoColorFlow
