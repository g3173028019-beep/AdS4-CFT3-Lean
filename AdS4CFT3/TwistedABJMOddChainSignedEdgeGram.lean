import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
/-! # Signed incidence Gram of the physical odd alternating chain
The two columns of each link update are the sum of its endpoint
unit vectors and the upper-minus-lower endpoint covector.
Distinct a links are disjoint, as are distinct b links. The mixed
Gram block is exactly I minus the lower shift, with unit
determinant, so the complete 2m×2m signed edge Gram is invertible.
The sign is dictated by the original low/high Bethe row convention. -/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.Star.OddChain
open Finset Matrix
abbrev ChainVertices (m:ℕ):=Fin (m+1)⊕Fin (m+1)
abbrev ChainEdges (m:ℕ):=Fin m⊕Fin m

def lowerEnd {m:ℕ}:ChainEdges m→Fin (m+1)
  | .inl i=>i.castSucc
  | .inr i=>i.succ
def upperEnd {m:ℕ}:ChainEdges m→Fin (m+1)
  | .inl i=>i.castSucc
  | .inr i=>i.castSucc

def incidenceSum (m:ℕ):Matrix (ChainVertices m) (ChainEdges m) ℂ:=
  fun v e=>match v with
  | .inl i=>if i=lowerEnd e then 1 else 0
  | .inr j=>if j=upperEnd e then 1 else 0

def incidenceDifference (m:ℕ):Matrix (ChainEdges m) (ChainVertices m) ℂ:=
  fun e v=>match v with
  | .inl i=>if i=lowerEnd e then -1 else 0
  | .inr j=>if j=upperEnd e then 1 else 0

theorem edge_gram_entry (m:ℕ)(e f:ChainEdges m):
    (incidenceDifference m*incidenceSum m) e f=
      (if upperEnd e=upperEnd f then 1 else 0)-
      (if lowerEnd e=lowerEnd f then 1 else 0):=by
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,incidenceSum,incidenceDifference]
  have L(i:Fin (m+1)):
      ((if i=lowerEnd e then -1 else 0):ℂ)*(if i=lowerEnd f then 1 else 0)=
       if i=lowerEnd e then -(if lowerEnd e=lowerEnd f then 1 else 0) else 0:=by
    by_cases h:i=lowerEnd e
    · by_cases H:lowerEnd e=lowerEnd f <;>simp [h,H]
    · simp [h]
  have U(i:Fin (m+1)):
      ((if i=upperEnd e then 1 else 0):ℂ)*(if i=upperEnd f then 1 else 0)=
       if i=upperEnd e then (if upperEnd e=upperEnd f then 1 else 0) else 0:=by
    by_cases h:i=upperEnd e
    · simp [h]
    · simp [h]
  simp_rw [L,U,sum_ite_eq']
  simp <;> ring

def crossGram (m:ℕ):Matrix (Fin m) (Fin m) ℂ:=
  fun i j=>(if i=j then 1 else 0)-(if i.val=j.val+1 then 1 else 0)

theorem crossGram_lower_triangular (m:ℕ):(crossGram m).IsLowerTriangular:=by
  intro i j H
  have X:i≠j:=ne_of_lt H
  have Y:i.val≠j.val+1:=by have T:i.val<j.val:=H;omega
  simp [crossGram,X,Y]

theorem crossGram_diagonal (m:ℕ)(i:Fin m):crossGram m i i=1:=by
  simp [crossGram]

theorem crossGram_det (m:ℕ):(crossGram m).det=1:=by
  rw [det_of_isLowerTriangular _ (crossGram_lower_triangular m)]
  simp [crossGram_diagonal]

theorem edge_gram_blocks (m:ℕ):
    incidenceDifference m*incidenceSum m=
      Matrix.fromBlocks 0 (crossGram m) (crossGram m)ᵀ 0:=by
  ext e f
  rw [edge_gram_entry]
  rcases e with i|i <;>rcases f with j|j
  · simp [lowerEnd,upperEnd]
  · have H:(i.castSucc:Fin (m+1))=j.succ↔i.val=j.val+1:=⟨fun h=>congrArg Fin.val h,fun h=>Fin.ext h⟩
    simp [lowerEnd,upperEnd,crossGram,H]
  · have H:(i.succ:Fin (m+1))=j.castSucc↔j.val=i.val+1:=⟨fun h=>(congrArg Fin.val h).symm,fun h=>Fin.ext h.symm⟩
    simp [lowerEnd,upperEnd,crossGram,H,eq_comm]
  · simp [lowerEnd,upperEnd]

theorem signed_edge_gram_nonzero(m:ℕ):
    (incidenceDifference m*incidenceSum m).det≠0:=by
  rw [edge_gram_blocks]
  have ident:Matrix.fromBlocks (0:Matrix (Fin m) (Fin m) ℂ) (crossGram m)
      (crossGram m)ᵀ 0 * Matrix.fromBlocks 0 (1:Matrix (Fin m) (Fin m) ℂ) 1 0 =
      Matrix.fromBlocks (crossGram m) 0 0 (crossGram m)ᵀ:=by
    rw [Matrix.fromBlocks_multiply]
    simp
  intro Z
  have E:=congrArg Matrix.det ident
  rw [det_mul,Z,zero_mul,det_fromBlocks_zero₂₁,det_transpose,crossGram_det,mul_one] at E
  exact zero_ne_one E

#print axioms edge_gram_blocks
#print axioms signed_edge_gram_nonzero
end AdS4CFT3.Twisted.CyclicSector.Star.OddChain

