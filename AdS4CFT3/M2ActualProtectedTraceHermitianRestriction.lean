import AdS4CFT3.M2ActualProtectedTracePolynomialEvaluation
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Diagonal tests separate the genuine protected single-matrix trace polynomials

Every actual Hermitian matrix has a unitary spectral resolution.
The verified finite color contraction similarity invariance
therefore converts vanishing on diagonal matrices to vanishing
on all Hermitians. Any complex matrix is H+iK with H,K Hermitian.
Restrict the genuine polynomial to the one-dimensional complex
line through H with direction K: it vanishes at every real
parameter, and hence at i. This proves arbitrary-matrix
vanishing including all nonnormal/nondiagonalizable matrices.
-/
noncomputable section
open scoped Classical ComplexStarModule
namespace AdS4CFT3.M2ActualProtectedTraceHermitianRestriction
open Matrix Complex MvPolynomial
open M2AllRankTraceGram (TraceType)
open M2ActualProtectedTracePolynomialFeatures (EdgeColor MatrixPoly literalOperator)
open M2ActualProtectedTracePolynomialEvaluation (Mat readMatrix actual_operator_similarity)
variable {N n:ℕ}

def linePolynomial (p:MatrixPoly N) (H K:Mat N):MvPolynomial Unit ℂ:=
  p.eval₂ C (fun e=>C (readMatrix H e)+X ()*C (readMatrix K e))

theorem line_eval (p:MatrixPoly N) (H K:Mat N) (t:ℂ):
    MvPolynomial.eval (fun _:Unit=>t) (linePolynomial p H K)=
      MvPolynomial.eval (readMatrix (H+t•K)) p:=by
  rw [linePolynomial,eval_eval₂]
  have E:(MvPolynomial.eval (fun _:Unit=>t)).comp C=RingHom.id ℂ:=by
    ext x
    simp
  rw [E,eval₂_id]
  have R:(fun e=>MvPolynomial.eval (fun _:Unit=>t) (C (readMatrix H e)+X ()*C (readMatrix K e)))=readMatrix (H+t•K):=by
    funext e
    simp [readMatrix,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  rw [R]

theorem hermitian_polynomial_separates (p:MatrixPoly N)
    (h:∀A:Mat N,A.IsHermitian→MvPolynomial.eval (readMatrix A) p=0):p=0:=by
  apply MvPolynomial.funext
  intro x
  let A:Mat N:=Matrix.of (fun i j=>x (i,j))
  change MvPolynomial.eval (readMatrix A) p=0
  let H:Mat N:=realPart A
  let K:Mat N:=imaginaryPart A
  let L:=linePolynomial p H K
  have atI:H+Complex.I•K=A:=realPart_add_I_smul_imaginaryPart A
  have realH (t:ℝ):(H+(t:ℂ)•K).IsHermitian:=by
    change star (H+(t:ℂ)•K)=_
    rw [star_add,star_smul,show star H=H from (realPart A).property,
      show star K=K from (imaginaryPart A).property]
    simp
  have Lzero:L=0:=by
    apply MvPolynomial.funext_set (fun _:Unit=>Set.range Complex.ofReal)
      (fun _=>Set.infinite_range_of_injective Complex.ofReal_injective)
    intro y Y
    obtain ⟨t,T⟩:=Y () (Set.mem_univ ())
    have E:y=fun _=>(t:ℂ):=funext fun u=>by cases u;exact T.symm
    rw [E,map_zero]
    change MvPolynomial.eval (fun _:Unit=>(t:ℂ)) (linePolynomial p H K)=0
    rw [line_eval]
    exact h _ (realH t)
  rw [←atI,←line_eval]
  change MvPolynomial.eval _ L=0
  rw [Lzero,map_zero]

theorem original_trace_zero_iff_diagonal (a:TraceType n→ℂ):
    literalOperator (N:=N) a=0↔
      ∀v:Fin N→ℂ,MvPolynomial.eval (readMatrix (Matrix.diagonal v)) (literalOperator (N:=N) a)=0:=by
  constructor
  · intro H v
    simp [H]
  · intro H
    apply hermitian_polynomial_separates
    intro A HA
    let U:=HA.eigenvectorUnitary
    let v:Fin N→ℂ:=Complex.ofReal ∘ HA.eigenvalues
    have S:A=(U:Mat N)*Matrix.diagonal v*star (U:Mat N):=by
      rw [HA.spectral_theorem,Unitary.conjStarAlgAut_apply]
      rfl
    rw [S,actual_operator_similarity _ _ _ _ (Unitary.coe_star_mul_self U)]
    exact H v

end M2ActualProtectedTraceHermitianRestriction
#print axioms AdS4CFT3.M2ActualProtectedTraceHermitianRestriction.original_trace_zero_iff_diagonal
