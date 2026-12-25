import AdS4CFT3.M2ActualProtectedDiagonalSymmetricImage
import AdS4CFT3.M2ActualLocalizedTraceDiagonalRadical
import AdS4CFT3.M2AllRankProtectedRealizedProduct

/-! # The actual measured highest-weight quotient is the full symmetric space

The original localized trace Gram's exact feature kernel is
the original diagonal trace map's kernel. Transport through
the standard quotient-to-range equivalences, and use the
verified full symmetric degree-n diagonal image. This yields
a linear equivalence of the actual measured protected space
and ordinary symmetric homogeneous polynomials, with the
original physical block product transported literally.
It is an algebraic equivalence in the specified sector,
not an isometry to a classical or angular scalar product.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2ActualProtectedSymmetricQuotient
open M2AllRankTraceGram (TraceType TraceCoefficients traceFeatureMap RealizedProtected actualProtectedQuotient
  actualQuotientEquiv represented traceRadical exact_measured_radical blockProduct realizedProduct
  realized_product_represented every_realized_represented)
open M2ActualLocalizedTraceDiagonalRadical (actual_localized_radical_iff_literal)
open M2ActualProtectedDiagonalTraceSpace (DiagPoly diagMap symmetricLayer diagMap_zero_iff_literal)
open M2ActualProtectedDiagonalSymmetricImage (actual_full_symmetric_diagonal_range)
open M2ActualProtectedDiagonalBlockProduct (actual_diag_product)

theorem measured_kernel_eq_diagonal (N n:ℕ):
    LinearMap.ker (traceFeatureMap N n)=LinearMap.ker (diagMap N n):=by
  ext a
  rw [exact_measured_radical,traceRadical,actual_localized_radical_iff_literal,LinearMap.mem_ker,diagMap_zero_iff_literal]

def measuredSymmetricEquiv (N n:ℕ):RealizedProtected N n≃ₗ[ℂ]symmetricLayer N n:=
  ((actualQuotientEquiv N n).symm.trans
    (Submodule.quotEquivOfEq _ _ (measured_kernel_eq_diagonal N n))).trans
      ((diagMap N n).quotKerEquivRange.trans
        (LinearEquiv.ofEq _ _ (actual_full_symmetric_diagonal_range N n)))

theorem represented_diagonal (N n:ℕ) (a:TraceCoefficients n):
    ((measuredSymmetricEquiv N n (represented N a)):DiagPoly N)=diagMap N n a:=by
  have H:(actualQuotientEquiv N n) (Submodule.Quotient.mk a)=represented N a:=by
    apply Subtype.ext
    exact LinearMap.quotKerEquivRange_apply_mk (traceFeatureMap N n) a
  unfold measuredSymmetricEquiv
  simp only [LinearEquiv.trans_apply]
  rw [←H,LinearEquiv.symm_apply_apply,Submodule.quotEquivOfEq_mk]
  exact LinearMap.quotKerEquivRange_apply_mk (diagMap N n) a

theorem actual_measured_product_diagonal {N m n:ℕ}
    (A:RealizedProtected N m) (B:RealizedProtected N n):
    ((measuredSymmetricEquiv N (m+n) (realizedProduct A B)):DiagPoly N)=
      ((measuredSymmetricEquiv N m A):DiagPoly N)*((measuredSymmetricEquiv N n B):DiagPoly N):=by
  obtain ⟨a,rfl⟩:=every_realized_represented A
  obtain ⟨b,rfl⟩:=every_realized_represented B
  rw [realized_product_represented,represented_diagonal,represented_diagonal,represented_diagonal,actual_diag_product]

theorem actual_measured_rank_symmetric (N n:ℕ):
    Module.finrank ℂ (RealizedProtected N n)=Module.finrank ℂ (symmetricLayer N n):=
  (measuredSymmetricEquiv N n).finrank_eq

end M2ActualProtectedSymmetricQuotient
#print axioms AdS4CFT3.M2ActualProtectedSymmetricQuotient.actual_measured_product_diagonal
#print axioms AdS4CFT3.M2ActualProtectedSymmetricQuotient.actual_measured_rank_symmetric
