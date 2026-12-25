import AdS4CFT3.D4FluxActualBalancedBlockChartCovariants
import AdS4CFT3.D4FluxActualCommonFlavorReference

/-! # Independence of reference polarization on actual diagonalizable vacua

For a balanced Cartan polynomial, a local covariant can be
constructed with any invertible flavor reference pencil, not just
the first scalar. Its actual ratio trace expression transforms
correctly for arbitrary non-diagonal color action. On an actual
simultaneously diagonalizable orbit, *all* choices of invertible
reference return the same required relative Cartan value. The
finite common-reference theorem guarantees a covering whenever
all brane rows are nonzero. This is a genuine vacuum dictionary
on all such strata, still not a global off-shell polynomial or
interacting quantum operator identification. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualGeneralReferenceCovariants
open Matrix MvPolynomial
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualMultiflavorBlockSemiInvariant (Mat Letters diagonalLetters colorAction)
open D4FluxActualReferenceRatioTrace (UnitMat conjugateMatrix conjugateLetters)
open D4FluxActualNonDiagonalChartTraceLift (TraceExpr cartanExpr ratioExpr ratioExpr_invariant diagonal_expr)
open D4FluxActualBalancedBlockChartCovariants (Balanced balanced_scale diagonalUnit)
open D4FluxActualCommonFlavorReference (pencil referenceValue pencil_covariance diagonal_pencil gauge_orbit_reference_iff)
open D4FluxActualSingleFlavorPhysicalSelection (Slot)
def generalRatios {n:ℕ} (A:Letters n) (B:UnitMat n):Letters n:=
  fun a=>A a*(↑B⁻¹:Mat n)
def generalCovariant {n:ℕ} (p:ℕ) (Q:TraceExpr n) (A:Letters n) (B:UnitMat n):ℂ:=
  B.val.det^p*ratioExpr Q (generalRatios A B)
theorem actual_ratios_covariance {n:ℕ} (A:Letters n) (B U W:UnitMat n):
    generalRatios (colorAction U.val W.val A) (U*B*W)=
      conjugateLetters U (generalRatios A B):=by
  funext a
  change (↑U*A a*↑W)*(↑((U*B*W)⁻¹:UnitMat n):Mat n)=
    ↑U*(A a*(↑B⁻¹:Mat n))*↑U⁻¹
  simp only [_root_.mul_inv_rev,Units.val_mul,Matrix.mul_assoc]
  rw [←Matrix.mul_assoc (W:Mat n) (↑W⁻¹:Mat n),Units.mul_inv,Matrix.one_mul]
theorem general_covariance {n p:ℕ} (Q:TraceExpr n) (A:Letters n) (B U W:UnitMat n):
    generalCovariant p Q (colorAction U.val W.val A) (U*B*W)=
      U.val.det^p*W.val.det^p*generalCovariant p Q A B:=by
  unfold generalCovariant
  rw [actual_ratios_covariance,ratioExpr_invariant]
  change ((U.val*B.val*W.val).det)^p*ratioExpr Q (generalRatios A B)=_
  rw [det_mul,det_mul,mul_pow,mul_pow]
  ring
def diagRatios {n:ℕ} (z:Fin n→Fin 4→ℂ) (d:Fin n→ℂ):Fin n→Fin 4→ℂ:=
  fun i a=>z i a/d i
theorem general_diagonal_ratios {n:ℕ} (z:Fin n→Fin 4→ℂ) (d:Fin n→ℂ)
    (H:∀i,d i≠0):
    generalRatios (diagonalLetters z) (diagonalUnit d H)=diagonalLetters (diagRatios z d):=by
  funext a
  change diagonal (fun i=>z i a)*diagonal (fun i=>(d i)⁻¹)=diagonal (fun i=>z i a/d i)
  rw [diagonal_mul_diagonal]
  simp [div_eq_mul_inv]
theorem general_diagonal_recovery {n p:ℕ} (F:Polys n) (Q:TraceExpr n) (E:cartanExpr Q=F)
    (H:Balanced p F) (z:Fin n→Fin 4→ℂ) (d:Fin n→ℂ) (D:∀i,d i≠0):
    generalCovariant p Q (diagonalLetters z) (diagonalUnit d D)=
      eval (fun ia:Slot n=>z ia.1 ia.2) F:=by
  rw [generalCovariant,general_diagonal_ratios]
  change (diagonal d).det^p*ratioExpr Q (diagonalLetters (diagRatios z d))=_
  rw [det_diagonal,diagonal_expr,E,←Finset.prod_pow]
  have L:=balanced_scale H d (fun ia=>diagRatios z d ia.1 ia.2)
  have G:(fun ia:Slot n=>d ia.1*diagRatios z d ia.1 ia.2)=(fun ia=>z ia.1 ia.2):=by
    funext ia;rw [diagRatios,mul_comm]
    exact div_mul_cancel₀ _ (D ia.1)
  rw [G] at L
  exact L.symm
theorem reference_nonzero_on_orbit {n:ℕ} (U W:UnitMat n) (z:Fin n→Fin 4→ℂ)
    (t:Fin 4→ℂ) (B:UnitMat n)
    (E:B.val=pencil t (colorAction U.val W.val (diagonalLetters z))):
    ∀i:Fin n,referenceValue t (z i)≠0:=by
  have Z:B.val.det≠0:=(Matrix.isUnits_det_units B).ne_zero
  rw [E,pencil_covariance,diagonal_pencil,det_mul,det_mul,det_diagonal] at Z
  have K:(∏i:Fin n,referenceValue t (z i))≠0:=by
    intro H;apply Z;rw [H,mul_zero,zero_mul]
  exact fun i=>(Finset.prod_ne_zero_iff.mp K) i (Finset.mem_univ _)
theorem reference_orbit_unit {n:ℕ} (U W:UnitMat n) (z:Fin n→Fin 4→ℂ)
    (t:Fin 4→ℂ) (B:UnitMat n)
    (E:B.val=pencil t (colorAction U.val W.val (diagonalLetters z))):
    B=U*diagonalUnit (fun i=>referenceValue t (z i)) (reference_nonzero_on_orbit U W z t B E)*W:=by
  apply Units.ext
  change B.val=U.val*diagonal (fun i=>referenceValue t (z i))*W.val
  rw [E,pencil_covariance,diagonal_pencil]
theorem reference_independent_value {n p:ℕ} (F:Polys n) (Q:TraceExpr n) (H:Balanced p F)
    (E:cartanExpr Q=F) (U W:UnitMat n) (z:Fin n→Fin 4→ℂ)
    (t:Fin 4→ℂ) (B:UnitMat n)
    (C:B.val=pencil t (colorAction U.val W.val (diagonalLetters z))):
    generalCovariant p Q (colorAction U.val W.val (diagonalLetters z)) B=
      U.val.det^p*W.val.det^p*eval (fun ia:Slot n=>z ia.1 ia.2) F:=by
  let D:=reference_nonzero_on_orbit U W z t B C
  have J:=reference_orbit_unit U W z t B C
  rw [J,general_covariance,general_diagonal_recovery F Q E H _ _ D]
theorem reference_independence {n p:ℕ} (F:Polys n) (Q:TraceExpr n) (H:Balanced p F)
    (E:cartanExpr Q=F) (U W:UnitMat n) (z:Fin n→Fin 4→ℂ)
    (t u:Fin 4→ℂ) (B C:UnitMat n)
    (hB:B.val=pencil t (colorAction U.val W.val (diagonalLetters z)))
    (hC:C.val=pencil u (colorAction U.val W.val (diagonalLetters z))):
    generalCovariant p Q (colorAction U.val W.val (diagonalLetters z)) B=
      generalCovariant p Q (colorAction U.val W.val (diagonalLetters z)) C:=by
  rw [reference_independent_value F Q H E U W z t B hB,
    reference_independent_value F Q H E U W z u C hC]
end AdS4CFT3.D4FluxActualGeneralReferenceCovariants
#print axioms AdS4CFT3.D4FluxActualGeneralReferenceCovariants.reference_independence
#print axioms AdS4CFT3.D4FluxActualGeneralReferenceCovariants.reference_independent_value
