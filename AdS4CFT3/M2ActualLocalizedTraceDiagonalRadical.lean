import AdS4CFT3.M2ActualProtectedTraceHermitianRestriction
import AdS4CFT3.M2AllRankProtectedTraceLocalizedGram

/-! # The genuine localized protected trace radical is precisely the diagonal trace ideal

Join the actual normalized k=1 zero-FI protected opposite-null
Gram to its original finite color features, to the literal
single-matrix polynomial, and then to its exact diagonal
restriction. The theorem applies to every rank, every degree,
and every complex linear combination of the actual closed
trace permutations. It concerns this specified protected
localized trace sector only, not an equality to angular norms.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2ActualLocalizedTraceDiagonalRadical
open MvPolynomial
open M2AllRankTraceGram (TraceType EdgeWord actualProtectedGram actual_finite_trace_radical averagedEdgeWeight
  averaged_edge_perm averaged_edge_positive actual_localized_feature_pair exact_diagonal coefficientVector finitePairing actual_finite_trace_gram)
open M2ActualProtectedTracePolynomialFeatures (MatrixPoly literalOperator feature_zero_iff_literal_zero)
open M2ActualProtectedTracePolynomialEvaluation (readMatrix)
open M2ActualProtectedTraceHermitianRestriction (original_trace_zero_iff_diagonal)
variable {N n:ℕ}

theorem actual_localized_radical_iff_literal (a:TraceType n→ℂ):
    actualProtectedGram a a N=0↔literalOperator (N:=N) a=0:=
  (actual_finite_trace_radical a N).2.trans (feature_zero_iff_literal_zero a)

theorem actual_localized_radical_iff_diagonal (a:TraceType n→ℂ):
    actualProtectedGram a a N=0↔
      ∀v:Fin N→ℂ,MvPolynomial.eval (readMatrix (Matrix.diagonal v)) (literalOperator (N:=N) a)=0:=
  (actual_localized_radical_iff_literal a).trans (original_trace_zero_iff_diagonal a)

theorem actual_gram_is_real (a:TraceType n→ℂ):(actualProtectedGram a a N).im=0:=by
  have H:=exact_diagonal (N:=N) averagedEdgeWeight averaged_edge_perm a
  change (n.factorial:ℂ)*finitePairing (N:=N) averagedEdgeWeight a a=_ at H
  have E:actualProtectedGram a a N=finitePairing (N:=N) averagedEdgeWeight a a:=by
    unfold M2AllRankTraceGram.actualProtectedGram finitePairing
    simp_rw [actual_localized_feature_pair]
  rw [←E] at H
  have I:=congrArg Complex.im H
  simp only [Complex.mul_im,Complex.natCast_re,Complex.natCast_im,zero_mul,add_zero,Complex.ofReal_im] at I
  exact (mul_eq_zero.mp I).resolve_left (show (n.factorial:ℝ)≠0 by exact_mod_cast Nat.factorial_ne_zero n)

theorem actual_positive_norm_iff_diagonal_nonzero (a:TraceType n→ℂ):
    0<(actualProtectedGram a a N).re↔
      ∃v:Fin N→ℂ,MvPolynomial.eval (readMatrix (Matrix.diagonal v)) (literalOperator (N:=N) a)≠0:=by
  constructor
  · intro H
    by_contra! Z
    rw [(actual_localized_radical_iff_diagonal a).mpr Z] at H
    simp at H
  · intro ⟨v,V⟩
    have Z:actualProtectedGram a a N≠0:=
      fun H=>V ((actual_localized_radical_iff_diagonal a).mp H v)
    exact lt_of_le_of_ne (actual_finite_trace_radical a N).1
      (fun H=>Z (Complex.ext H.symm (actual_gram_is_real a)))

end M2ActualLocalizedTraceDiagonalRadical
#print axioms AdS4CFT3.M2ActualLocalizedTraceDiagonalRadical.actual_localized_radical_iff_diagonal
#print axioms AdS4CFT3.M2ActualLocalizedTraceDiagonalRadical.actual_positive_norm_iff_diagonal_nonzero
