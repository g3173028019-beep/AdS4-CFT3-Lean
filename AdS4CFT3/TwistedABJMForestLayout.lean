import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
/-! # Rank budgets and vertex labels of a balanced finite collision forest
A component is an odd alternating path with excess ±1, including
the m=0 isolated lower or upper vertex. Total rank equality is
equivalent to equal numbers of left- and right-excess components.
The signed exponent separation |e_i-e_j| ≤ N follows from the
actual rank budgets. Thus the single-chain resonance exclusion
with maximum d=N is already sufficient for all finite forest
intercomponent constraints. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.Star.Forest
open Finset

inductive Excess where
  | left
  | right
  deriving DecidableEq, Fintype

structure Shape (C:Type*) where
  halfLength:C→ℕ
  excess:C→Excess

namespace Shape
variable {C:Type*}[Fintype C](D:Shape C)

def lowerSize (c:C):ℕ:=match D.excess c with
  | .left=>D.halfLength c+1
  | .right=>D.halfLength c

def upperSize (c:C):ℕ:=match D.excess c with
  | .left=>D.halfLength c
  | .right=>D.halfLength c+1

def signedExponent(c:C):ℤ:=match D.excess c with
  | .left=>(D.halfLength c:ℤ)
  | .right=> -(D.halfLength c:ℤ)-1

def leftCount:ℕ:=((univ:Finset C).filter (fun c=>D.excess c=.left)).card
def rightCount:ℕ:=((univ:Finset C).filter (fun c=>D.excess c=.right)).card
def totalLower:ℕ:=∑c:C,D.lowerSize c
def totalUpper:ℕ:=∑c:C,D.upperSize c
def totalEdges:ℕ:=∑c:C,2*D.halfLength c

abbrev LowerVertices:=Σ c:C,Fin (D.lowerSize c)
abbrev UpperVertices:=Σ c:C,Fin (D.upperSize c)
abbrev EdgeVertices:=Σ c:C,Fin (D.halfLength c)⊕Fin (D.halfLength c)
abbrev Components:=C

theorem lower_count_decompose:
    D.totalLower=(∑c:C,D.halfLength c)+D.leftCount:=by
  have E(c:C):D.lowerSize c=D.halfLength c+(if D.excess c=.left then 1 else 0):=by
    cases H:D.excess c <;>simp [lowerSize,H]
  simp_rw [totalLower,E,sum_add_distrib,leftCount]
  simp [Finset.sum_ite]

theorem upper_count_decompose:
    D.totalUpper=(∑c:C,D.halfLength c)+D.rightCount:=by
  have E(c:C):D.upperSize c=D.halfLength c+(if D.excess c=.right then 1 else 0):=by
    cases H:D.excess c <;>simp [upperSize,H]
  simp_rw [totalUpper,E,sum_add_distrib,rightCount]
  simp [Finset.sum_ite]

theorem balance_iff_excess_count:
    D.totalLower=D.totalUpper↔D.leftCount=D.rightCount:=by
  rw [D.lower_count_decompose,D.upper_count_decompose]
  omega

theorem vertex_count_minus_edges:
    D.totalLower+D.totalUpper=D.totalEdges+Fintype.card C:=by
  unfold totalLower totalUpper totalEdges
  rw [←sum_add_distrib]
  have E(c:C):D.lowerSize c+D.upperSize c=2*D.halfLength c+1:=by
    cases H:D.excess c <;>simp [lowerSize,upperSize,H] <;>omega
  simp [E,sum_add_distrib]

theorem lower_vertex_card:Fintype.card D.LowerVertices=D.totalLower:=by
  simp [LowerVertices,totalLower,Fintype.card_sigma]
theorem upper_vertex_card:Fintype.card D.UpperVertices=D.totalUpper:=by
  simp [UpperVertices,totalUpper,Fintype.card_sigma]
theorem edge_vertex_card:Fintype.card D.EdgeVertices=D.totalEdges:=by
  simp [EdgeVertices,totalEdges,Fintype.card_sigma,Fintype.card_sum,two_mul]

theorem component_lower_le_total(c:C):D.lowerSize c≤D.totalLower:=
  single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ c)
theorem component_upper_le_total(c:C):D.upperSize c≤D.totalUpper:=
  single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ c)

private theorem pair_le_total {f:C→ℕ}{c d:C}(N:c≠d):
    f c+f d≤∑i:C,f i:=by
  have H:({c,d}:Finset C)⊆univ:=subset_univ _
  have E:(∑i∈({c,d}:Finset C),f i)≤∑i:C,f i:=sum_le_sum_of_subset_of_nonneg H (fun _ _ _=>Nat.zero_le _)
  simpa [N] using E

/-- Every two components in an equal-rank U(N)×U(N) forest fit
the signed exponent gap bound, including opposite excess. -/
theorem signed_exponent_gap_at_rank {N:ℕ}(L:D.totalLower=N)(U:D.totalUpper=N)
    (c d:C):-(N:ℤ)≤D.signedExponent c-D.signedExponent d∧
      D.signedExponent c-D.signedExponent d≤N:=by
  by_cases E:c=d
  · subst d;simp
  have lc:=D.component_lower_le_total c
  have ld:=D.component_lower_le_total d
  have uc:=D.component_upper_le_total c
  have ud:=D.component_upper_le_total d
  rw [L] at lc ld
  rw [U] at uc ud
  have LP:=pair_le_total (f:=D.lowerSize) E
  have UP:=pair_le_total (f:=D.upperSize) E
  change D.lowerSize c+D.lowerSize d≤D.totalLower at LP
  change D.upperSize c+D.upperSize d≤D.totalUpper at UP
  rw [L] at LP
  rw [U] at UP
  cases H:D.excess c <;>cases J:D.excess d <;>
    simp [lowerSize,upperSize,signedExponent,H,J] at lc ld uc ud LP UP ⊢ <;> omega

/-- One normalized lattice exponent at each vertex; the integer
offset changes sign for right-excess, and the lower/upper vertices
then attach to exactly the same common amplitude. -/
def lowerLattice(c:C)(i:Fin (D.lowerSize c)):ℤ:=match D.excess c with
  | .left=>(i.val:ℤ)
  | .right=>(i.val:ℤ)-(D.halfLength c:ℤ)

def upperLattice(c:C)(j:Fin (D.upperSize c)):ℤ:=match D.excess c with
  | .left=>(j.val:ℤ)+1
  | .right=>(j.val:ℤ)-(D.halfLength c:ℤ)

theorem lowerLattice_injective(c:C):Function.Injective (D.lowerLattice c):=by
  intro i j H
  cases E:D.excess c <;>simp [lowerLattice,E] at H <;>exact Fin.ext (by omega)

theorem upperLattice_injective(c:C):Function.Injective (D.upperLattice c):=by
  intro i j H
  cases E:D.excess c <;>simp [upperLattice,E] at H <;>exact Fin.ext (by omega)

theorem signedExponent_excess_length_injective(c d:C)
    (H:D.signedExponent c=D.signedExponent d):
    D.excess c=D.excess d∧D.halfLength c=D.halfLength d:=by
  cases E:D.excess c <;>cases F:D.excess d <;>
    simp [signedExponent,E,F] at H ⊢ <;>omega

#print axioms balance_iff_excess_count
#print axioms signed_exponent_gap_at_rank
end Shape
end AdS4CFT3.Twisted.CyclicSector.Star.Forest

