import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic

/-! # Actual non-diagonal four-letter fixed-flux block semi-invariants

For an equal magnetic block of rank n and positive monopole weight p,
polarized scalar color matrices A_a carry the common left/right
bifundamental action. For arbitrary auxiliary p×p matrices B_a the
true polynomial det(Σ A_a ⊗ B_a) transforms with determinant character
power p under both color groups. Its homogeneous degree is n*p, the
expected electric dressing charge in this block. On a simultaneously
diagonal tuple it equals the product of the actual scalar auxiliary
determinants at each brane. We impose no mutual commutativity off
diagonal; these are honest covariants of the microscopic letters.
They need not exhaust a quantum BPS cohomology. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualMultiflavorBlockSemiInvariant
open Matrix MvPolynomial
open scoped Kronecker
abbrev Mat (n:ℕ):=Matrix (Fin n) (Fin n) ℂ
abbrev Letters (n:ℕ):=Fin 4→Mat n
abbrev Vars (n:ℕ):=Fin 4 × (Fin n × Fin n)
abbrev ColorPolys (n:ℕ):=MvPolynomial (Vars n) ℂ
def blowup {n p:ℕ} (A:Letters n) (B:Letters p):Matrix (Fin n × Fin p) (Fin n × Fin p) ℂ:=
  ∑a:Fin 4,A a ⊗ₖ B a
def semiInvariant {n p:ℕ} (A:Letters n) (B:Letters p):ℂ:=(blowup A B).det
def colorAction {n:ℕ} (U W:Mat n) (A:Letters n):Letters n:=
  fun a=>U*A a*W
def matrixPolynomial {n p:ℕ} (B:Letters p):
    Matrix (Fin n × Fin p) (Fin n × Fin p) (ColorPolys n):=
  Matrix.of fun i j=>∑a:Fin 4,C (B a i.2 j.2)*X (a,(i.1,j.1))
def actualPolynomial {n p:ℕ} (B:Letters p):ColorPolys n:=
  (matrixPolynomial B).det
def entries {n:ℕ} (A:Letters n):Vars n→ℂ:=fun x=>A x.1 x.2.1 x.2.2
theorem polynomial_evaluation {n p:ℕ} (A:Letters n) (B:Letters p):
    eval (entries A) (actualPolynomial B)=semiInvariant A B:=by
  rw [actualPolynomial,RingHom.map_det,semiInvariant]
  congr 1;apply Matrix.ext;intro i j
  change eval (entries A) (∑a:Fin 4,C (B a i.2 j.2)*X (a,(i.1,j.1)))=_
  simp only [map_sum,map_mul,eval_C,eval_X,entries,blowup,Matrix.sum_apply,Matrix.kroneckerMap_apply]
  apply Finset.sum_congr rfl;intro a _;ring
theorem blowup_covariance {n p:ℕ} (A:Letters n) (B:Letters p) (U W:Mat n):
    blowup (colorAction U W A) B=
      (U⊗ₖ(1:Mat p))*blowup A B*(W⊗ₖ(1:Mat p)):=by
  unfold blowup colorAction
  rw [Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl;intro a _
  rw [←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul,one_mul,mul_one]
theorem exact_color_character {n p:ℕ} (A:Letters n) (B:Letters p) (U W:Mat n):
    semiInvariant (colorAction U W A) B=U.det^p*W.det^p*semiInvariant A B:=by
  rw [semiInvariant,blowup_covariance,det_mul,det_mul,det_kronecker,det_kronecker]
  simp [semiInvariant]
  ring
/-- In the actual two-unitary gauge action W=V†, this is the
    required relative determinant character. -/
theorem gauge_character {n p:ℕ} (A:Letters n) (B:Letters p) (U V:Mat n):
    eval (entries (colorAction U Vᴴ A)) (actualPolynomial B)=
      U.det^p*star (V.det)^p*eval (entries A) (actualPolynomial B):=by
  rw [polynomial_evaluation,polynomial_evaluation,exact_color_character,Matrix.det_conjTranspose]
theorem homogeneous_block_charge {n p:ℕ} (B:Letters p):
    (actualPolynomial (n:=n) B).IsHomogeneous (n*p):=by
  classical
  rw [actualPolynomial,Matrix.det_apply']
  apply IsHomogeneous.sum;intro π _
  have E:(∏i:Fin n×Fin p,matrixPolynomial B (π i) i).IsHomogeneous (n*p):=by
    have H:=IsHomogeneous.prod (Finset.univ:Finset (Fin n×Fin p))
      (fun i=>matrixPolynomial B (π i) i) (fun _=>1) (fun i _=>by
        change (∑a:Fin 4,C (B a (π i).2 i.2)*X (a,((π i).1,i.1))).IsHomogeneous 1
        apply IsHomogeneous.sum
        intro a _
        exact isHomogeneous_C_mul_X _ _)
    simpa using H
  rw [show ((Equiv.Perm.sign π:ℤ):ColorPolys n)=C ((Equiv.Perm.sign π:ℤ):ℂ) by simp]
  exact E.C_mul _
def diagonalLetters {n:ℕ} (z:Fin n→Fin 4→ℂ):Letters n:=
  fun a=>diagonal (fun i=>z i a)
def auxiliaryPencil {p:ℕ} (B:Letters p) (z:Fin 4→ℂ):Mat p:=
  ∑a:Fin 4,z a • B a
theorem diagonal_blowup {n p:ℕ} (B:Letters p) (z:Fin n→Fin 4→ℂ):
    (blowup (diagonalLetters z) B).submatrix (Equiv.prodComm (Fin p) (Fin n))
      (Equiv.prodComm (Fin p) (Fin n))=
      blockDiagonal (fun i=>auxiliaryPencil B (z i)):=by
  apply Matrix.ext;intro x y
  rcases x with ⟨u,i⟩;rcases y with ⟨v,j⟩
  simp only [Matrix.submatrix_apply,Equiv.prodComm_apply,blowup,Matrix.sum_apply,
    Matrix.kroneckerMap_apply,diagonalLetters,Matrix.diagonal_apply,blockDiagonal_apply,
    auxiliaryPencil]
  by_cases H:i=j
  · subst j;simp
  · simp [H]
theorem exact_diagonal_factorization {n p:ℕ} (B:Letters p) (z:Fin n→Fin 4→ℂ):
    semiInvariant (diagonalLetters z) B=∏i:Fin n,(auxiliaryPencil B (z i)).det:=by
  rw [semiInvariant,←det_submatrix_equiv_self (Equiv.prodComm (Fin p) (Fin n)),
    diagonal_blowup,det_blockDiagonal]
end AdS4CFT3.D4FluxActualMultiflavorBlockSemiInvariant
#print axioms AdS4CFT3.D4FluxActualMultiflavorBlockSemiInvariant.gauge_character
#print axioms AdS4CFT3.D4FluxActualMultiflavorBlockSemiInvariant.homogeneous_block_charge
#print axioms AdS4CFT3.D4FluxActualMultiflavorBlockSemiInvariant.exact_diagonal_factorization
