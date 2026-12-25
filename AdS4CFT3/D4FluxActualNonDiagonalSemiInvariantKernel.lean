import AdS4CFT3.D4FluxActualMultiflavorBlockSemiInvariant
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Genuine off-diagonal weight-two covariants and the diagonal restriction kernel

Transposing an auxiliary determinant pencil does not change any
Cartan evaluation. For noncommuting color letters it *can* change
the actual determinant. At rank two an explicit pair of off-diagonal
matrix units gives distinct values 4 and 3 despite identical
diagonal restrictions. Their difference is a nonzero genuine
weight-two semi-invariant of degree four, invisible to the diagonal
vacuum ring. On an invertible reference letter it vanishes whenever
the corresponding two chiral pencil ratios commute, by the exact
Schur complement identity. Thus an identification of all raw
microscopic semi-invariants with the vacuum Cartan ring would be
incorrect without a dynamical quotient. This is not asserted to be
an additional protected quantum operator. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualNonDiagonalSemiInvariantKernel
open Matrix MvPolynomial
open D4FluxActualMultiflavorBlockSemiInvariant
open scoped Kronecker
def transAux {p:ℕ} (B:Letters p):Letters p:=fun a=>(B a)ᵀ
theorem auxiliary_transpose {p:ℕ} (B:Letters p) (z:Fin 4→ℂ):
    auxiliaryPencil (transAux B) z=(auxiliaryPencil B z)ᵀ:=by
  apply Matrix.ext;intro i j
  simp [auxiliaryPencil,transAux,Matrix.sum_apply,Matrix.transpose_apply]
theorem equal_cartan {n p:ℕ} (B:Letters p) (z:Fin n→Fin 4→ℂ):
    semiInvariant (diagonalLetters z) B=semiInvariant (diagonalLetters z) (transAux B):=by
  rw [exact_diagonal_factorization,exact_diagonal_factorization]
  simp only [auxiliary_transpose,det_transpose]
def difference {n p:ℕ} (B:Letters p):ColorPolys n:=
  actualPolynomial B-actualPolynomial (transAux B)
theorem cartan_kernel {n p:ℕ} (B:Letters p) (z:Fin n→Fin 4→ℂ):
    eval (entries (diagonalLetters z)) (difference B)=0:=by
  rw [difference,map_sub,polynomial_evaluation,polynomial_evaluation,equal_cartan,sub_self]
theorem difference_character {n p:ℕ} (B:Letters p) (A:Letters n) (U V:Mat n):
    eval (entries (colorAction U Vᴴ A)) (difference B)=
      U.det^p*star (V.det)^p*eval (entries A) (difference B):=by
  rw [difference,map_sub,map_sub,gauge_character,gauge_character];ring
theorem difference_homogeneous {n p:ℕ} (B:Letters p):
    (difference (n:=n) B).IsHomogeneous (n*p):=
  (homogeneous_block_charge B).sub (homogeneous_block_charge (transAux B))
def aux:Letters 2:=![!![1,0;0,0],!![0,0;0,1],!![0,1;0,0],!![0,0;1,0]]
def blockEquiv (n:ℕ):(Fin n⊕Fin n)≃Fin n × Fin 2 where
  toFun x:=match x with | .inl i=>(i,0) | .inr i=>(i,1)
  invFun x:=if x.2=0 then Sum.inl x.1 else Sum.inr x.1
  left_inv x:=by cases x <;>simp
  right_inv x:=by rcases x with ⟨i,j⟩;fin_cases j <;>simp
theorem block_form {n:ℕ} (A:Letters n):
    (blowup A aux).submatrix (blockEquiv n) (blockEquiv n)=
      Matrix.fromBlocks (A 0) (A 2) (A 3) (A 1):=by
  apply Matrix.ext;intro i j
  cases i <;>cases j <;>
    simp [blockEquiv,blowup,aux,Matrix.kroneckerMap_apply,Matrix.sum_apply,Fin.sum_univ_four]
theorem block_transposed_form {n:ℕ} (A:Letters n):
    (blowup A (transAux aux)).submatrix (blockEquiv n) (blockEquiv n)=
      Matrix.fromBlocks (A 0) (A 3) (A 2) (A 1):=by
  apply Matrix.ext;intro i j
  cases i <;>cases j <;>
    simp [blockEquiv,blowup,aux,transAux,Matrix.kroneckerMap_apply,Matrix.sum_apply,Fin.sum_univ_four]
theorem actual_block_det {n:ℕ} (A:Letters n):
    semiInvariant A aux=(Matrix.fromBlocks (A 0) (A 2) (A 3) (A 1)).det:=by
  rw [semiInvariant,←Matrix.det_submatrix_equiv_self (blockEquiv n),block_form]
theorem actual_block_transposed_det {n:ℕ} (A:Letters n):
    semiInvariant A (transAux aux)=(Matrix.fromBlocks (A 0) (A 3) (A 2) (A 1)).det:=by
  rw [semiInvariant,←Matrix.det_submatrix_equiv_self (blockEquiv n),block_transposed_form]
def sample:Letters 2:=![1,!![2,0;0,3],!![0,1;0,0],!![0,0;1,0]]
theorem sample_first:semiInvariant sample aux=4:=by
  rw [actual_block_det]
  change (Matrix.fromBlocks (1:Mat 2) (!![0,1;0,0]) (!![0,0;1,0]) (!![2,0;0,3])).det=4
  rw [Matrix.det_fromBlocks_one₁₁,Matrix.det_fin_two]
  norm_num [Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two]
theorem sample_second:semiInvariant sample (transAux aux)=3:=by
  rw [actual_block_transposed_det]
  change (Matrix.fromBlocks (1:Mat 2) (!![0,0;1,0]) (!![0,1;0,0]) (!![2,0;0,3])).det=3
  rw [Matrix.det_fromBlocks_one₁₁,Matrix.det_fin_two]
  norm_num [Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two]
theorem difference_nonzero:difference (n:=2) aux≠0:=by
  intro E
  have H:=congrArg (eval (entries sample)) E
  rw [difference,map_sub,polynomial_evaluation,polynomial_evaluation,sample_first,sample_second,map_zero] at H
  norm_num at H
theorem vanishes_on_commuting_chart {n:ℕ} (A:Letters n) [Invertible (A 0)]
    (F:A 2*⅟(A 0)*A 3=A 3*⅟(A 0)*A 2):
    eval (entries A) (difference aux)=0:=by
  rw [difference,map_sub,polynomial_evaluation,polynomial_evaluation,
    actual_block_det,actual_block_transposed_det,
    Matrix.det_fromBlocks₁₁,Matrix.det_fromBlocks₁₁,F,sub_self]
end AdS4CFT3.D4FluxActualNonDiagonalSemiInvariantKernel
#print axioms AdS4CFT3.D4FluxActualNonDiagonalSemiInvariantKernel.difference_nonzero
#print axioms AdS4CFT3.D4FluxActualNonDiagonalSemiInvariantKernel.cartan_kernel
#print axioms AdS4CFT3.D4FluxActualNonDiagonalSemiInvariantKernel.vanishes_on_commuting_chart
