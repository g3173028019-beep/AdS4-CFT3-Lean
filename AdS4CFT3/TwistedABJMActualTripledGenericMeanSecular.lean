import AdS4CFT3.TwistedABJMActualTripledGenericMeanMatrix
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Exact rank-two mean-mode secular factor of the actual generic Fourier matrices
The constant off-diagonal correction is an exact two-column/two-row
factorization U V. Weinstein--Aronszajn reduces each true generic
character determinant to its centered four-letter determinant times
one two-by-two determinant. Its entries are actual centered inverse
mean responses, not a guessed scalar or continuum approximation.
This isolates the genuinely unresolved generic mean-channel smallness.
-/
noncomputable section
open scoped Classical Matrix ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GenericMeanCorrection
open Complex Finset Matrix
variable {N:ℕ}
set_option backward.isDefEq.respectTransparency false

def centerColumns(N:ℕ):Matrix (Node N) (Fin 2) ℂ:=Matrix.of fun i t=>match i with
  | .inl _=>if t=0 then 1 else 0
  | .inr _=>if t=1 then 1 else 0

def centerRows(N:ℕ)(c d:ℂ):Matrix (Fin 2) (Node N) ℂ:=Matrix.of fun t i=>match i with
  | .inl _=>if t=1 then d else 0
  | .inr _=>if t=0 then c else 0

theorem meanRankTwo_factor(N:ℕ)(c d:ℂ):meanRankTwo N c d=centerColumns N*centerRows N c d:=by
  ext i j
  cases i <;> cases j <;>simp [meanRankTwo,centerColumns,centerRows,Matrix.mul_apply,Fin.sum_univ_two]

def meanSecularMatrix(T:Matrix (Node N) (Node N) ℂ)(c d:ℂ):Matrix (Fin 2) (Fin 2) ℂ:=
  1+centerRows N c d*T⁻¹*centerColumns N

def meanSecularFactor(T:Matrix (Node N) (Node N) ℂ)(c d:ℂ):ℂ:=(meanSecularMatrix T c d).det

theorem actual_mean_rank_two_det(T:Matrix (Node N) (Node N) ℂ)(H:IsUnit T.det)(c d:ℂ):
    (T+meanRankTwo N c d).det=T.det*meanSecularFactor T c d:=by
  rw [meanRankTwo_factor]
  exact Matrix.det_add_mul _ _ H

def centeredInverseMean(T:Matrix (Node N) (Node N) ℂ)(s t:Fin 2):ℂ:=
  ∑i:Fin N,∑j:Fin N,T⁻¹ (if s=0 then .inl i else .inr i) (if t=0 then .inl j else .inr j)

theorem secular_entries(T:Matrix (Node N) (Node N) ℂ)(c d:ℂ):
    (meanSecularMatrix T c d) 0 0=1+c*centeredInverseMean T 1 0∧
    (meanSecularMatrix T c d) 0 1=c*centeredInverseMean T 1 1∧
    (meanSecularMatrix T c d) 1 0=d*centeredInverseMean T 0 0∧
    (meanSecularMatrix T c d) 1 1=1+d*centeredInverseMean T 0 1:=by
  have E(a b:Fin 2):((centerRows N c d*T⁻¹)*centerColumns N) a b=
      (if a=0 then c else d)*centeredInverseMean T (if a=0 then 1 else 0) b:=by
    fin_cases a <;>fin_cases b <;>
      simp [Matrix.mul_apply,Fintype.sum_sum_type,centerRows,centerColumns,centeredInverseMean,mul_sum]
    all_goals rw [sum_comm]
  constructor
  · simp [meanSecularMatrix,E]
  constructor
  · simp [meanSecularMatrix,E]
  constructor
  · simp [meanSecularMatrix,E]
  · simp [meanSecularMatrix,E]

theorem mean_secular_factor_explicit(T:Matrix (Node N) (Node N) ℂ)(c d:ℂ):
    meanSecularFactor T c d=(1+c*centeredInverseMean T 1 0)*(1+d*centeredInverseMean T 0 1)-
      (c*centeredInverseMean T 1 1)*(d*centeredInverseMean T 0 0):=by
  have E:=secular_entries T c d
  rw [meanSecularFactor,Matrix.det_fin_two,E.1,E.2.1,E.2.2.1,E.2.2.2]

theorem mean_corrected_det_nonzero_iff(T:Matrix (Node N) (Node N) ℂ)(H:T.det≠0)(c d:ℂ):
    (T+meanRankTwo N c d).det≠0↔meanSecularFactor T c d≠0:=by
  rw [actual_mean_rank_two_det T (isUnit_iff_ne_zero.mpr H)]
  exact mul_ne_zero_iff.trans (and_iff_right H)

end AdS4CFT3.Twisted.CyclicSector.GenericMeanCorrection
#print axioms AdS4CFT3.Twisted.CyclicSector.GenericMeanCorrection.actual_mean_rank_two_det
#print axioms AdS4CFT3.Twisted.CyclicSector.GenericMeanCorrection.mean_secular_factor_explicit
