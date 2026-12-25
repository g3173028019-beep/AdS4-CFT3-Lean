import AdS4CFT3.M2ActualProtectedTraceHermitianRestriction
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-! # Original trace diagonal restriction as a homogeneous linear map

The true restriction substitutes diagonal polynomial variables
for equal-color edges and zero for all unequal-color edges.
Its image is symmetric by an exact relabeling of original
finite colors, and the original total trace degree is preserved.
It is a concrete linear map on the same trace permutations
as the verified actual localized protected Gram.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2ActualProtectedDiagonalTraceSpace
open Finset MvPolynomial
open M2AllRankTraceGram (TraceType Coloring EdgeWord)
open M2ActualProtectedTracePolynomialFeatures (EdgeColor MatrixPoly literalTrace literalOperator)
open M2ActualProtectedTracePolynomialEvaluation (Mat readMatrix contract actual_trace_eval actual_operator_eval actual_operator_homogeneous)
open M2ActualProtectedTraceHermitianRestriction (original_trace_zero_iff_diagonal)
variable {N n:ℕ}

abbrev DiagPoly (N:ℕ):=MvPolynomial (Fin N) ℂ

def diagSlot (e:EdgeColor N):DiagPoly N:=if e.1=e.2 then X e.1 else 0

def diagonalRestrict:MatrixPoly N→ₐ[ℂ]DiagPoly N:=aeval diagSlot

theorem eval_diagonalRestrict (p:MatrixPoly N) (v:Fin N→ℂ):
    MvPolynomial.eval v (diagonalRestrict p)=MvPolynomial.eval (readMatrix (Matrix.diagonal v)) p:=by
  rw [diagonalRestrict,aeval_def,eval_eval₂]
  have E:(MvPolynomial.eval v).comp (algebraMap ℂ (DiagPoly N))=RingHom.id ℂ:=by
    ext x
    simp
  rw [E,eval₂_id]
  have F:(fun e=>MvPolynomial.eval v (diagSlot e))=readMatrix (Matrix.diagonal v):=by
    funext e
    by_cases Z:e.1=e.2 <;>simp [diagSlot,readMatrix,Matrix.diagonal_apply,Z]
  rw [F]

theorem original_diag_homogeneous (a:TraceType n→ℂ):
    (diagonalRestrict (literalOperator (N:=N) a)).IsHomogeneous n:=by
  have H:=actual_operator_homogeneous (N:=N) a
  have E:=H.eval₂ C (diagSlot (N:=N)) (fun r=>isHomogeneous_C _ _) (n:=1) (fun e=>by
    unfold diagSlot
    split
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_zero _ _ _)
  simpa [diagonalRestrict,aeval_def] using E

def colorRelabel (π:Equiv.Perm (Fin N)):Coloring N n≃Coloring N n where
  toFun u:=π∘u
  invFun u:=π.symm∘u
  left_inv u:=by funext i;simp
  right_inv u:=by funext i;simp

theorem contract_relabel_diagonal (s:TraceType n) (π:Equiv.Perm (Fin N)) (v:Fin N→ℂ):
    contract s (Matrix.diagonal (v∘π))=contract s (Matrix.diagonal v):=by
  unfold contract
  conv_rhs => rw [←Equiv.sum_comp (colorRelabel (n:=n) π)]
  apply sum_congr rfl
  intro u _
  apply prod_congr rfl
  intro i _
  simp [Matrix.diagonal_apply,colorRelabel,π.injective.eq_iff]

theorem original_diag_symmetric (a:TraceType n→ℂ):
    (diagonalRestrict (literalOperator (N:=N) a)).IsSymmetric:=by
  intro π
  apply MvPolynomial.funext
  intro v
  rw [eval_rename,eval_diagonalRestrict,eval_diagonalRestrict,actual_operator_eval,actual_operator_eval]
  apply sum_congr rfl
  intro s _
  rw [contract_relabel_diagonal]

def diagTrace (s:TraceType n):DiagPoly N:=diagonalRestrict (literalTrace s)

def diagMap (N n:ℕ):(TraceType n→ℂ)→ₗ[ℂ] DiagPoly N where
  toFun a:=diagonalRestrict (literalOperator a)
  map_add' a b:=by
    unfold literalOperator
    simp only [Pi.add_apply,add_smul,sum_add_distrib,map_add]
  map_smul' c a:=by
    unfold literalOperator
    simp only [Pi.smul_apply,smul_eq_mul,←smul_smul,←Finset.smul_sum,map_smul,RingHom.id_apply]

theorem diagMap_apply (a:TraceType n→ℂ):
    diagMap N n a=∑s:TraceType n,a s • diagTrace (N:=N) s:=by
  change diagonalRestrict (literalOperator a)=_
  simp [literalOperator,diagTrace]

theorem diagMap_zero_iff_literal (a:TraceType n→ℂ):
    diagMap N n a=0↔literalOperator (N:=N) a=0:=by
  change diagonalRestrict (literalOperator a)=0↔_
  constructor
  · intro H
    apply (original_trace_zero_iff_diagonal a).mpr
    intro v
    rw [←eval_diagonalRestrict,H,map_zero]
  · intro H
    rw [H,map_zero]

def symmetricLayer (N n:ℕ):Submodule ℂ (DiagPoly N):=
  homogeneousSubmodule (Fin N) ℂ n⊓(symmetricSubalgebra (Fin N) ℂ).toSubmodule

theorem original_diag_range_in_symmetric:
    LinearMap.range (diagMap N n)≤symmetricLayer N n:=by
  intro f F
  obtain ⟨a,rfl⟩:=F
  exact ⟨original_diag_homogeneous a,original_diag_symmetric a⟩

end M2ActualProtectedDiagonalTraceSpace
#print axioms AdS4CFT3.M2ActualProtectedDiagonalTraceSpace.original_diag_range_in_symmetric
