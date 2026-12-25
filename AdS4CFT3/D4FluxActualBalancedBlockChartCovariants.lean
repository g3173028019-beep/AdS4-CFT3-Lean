import AdS4CFT3.D4FluxActualNonDiagonalChartTraceLift

/-! # Actual local mixed-flavor equal-flux covariant dictionary

A Cartan polynomial at equal positive magnetic flux has the same
electric row degree p=k*m on each brane. On the open reference
chart z_{i,0}≠0, it factors as the p-th determinant power of the
reference letter times a Weyl invariant polynomial in the ratios.
The full classical Weyl polynomial has an actual non-diagonal
conjugation-invariant ordered trace lift from the preceding file.
Multiplying by det A_0^p furnishes an honest relative covariant
on that chart, with exactly the required determinant character
under the true bifundamental action. This covers every balanced
Cartan polynomial on this chart; it does not assert regular
extension off the chart or a quantum disorder operator OPE. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualBalancedBlockChartCovariants
open Matrix MvPolynomial
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualMultiflavorBlockSemiInvariant (Mat Letters diagonalLetters)
open D4FluxActualReferenceRatioTrace (UnitMat ReferenceChart realized gauge chart_relative_det gauge)
open D4FluxActualNonDiagonalChartTraceLift (TraceExpr cartanExpr ratioExpr ratioExpr_invariant diagonal_expr cartan_surjective)
open D4FluxActualMultiflavorResidualRing (row weight rowPhase phase_factor WeylInvariant)
open D4FluxActualSingleFlavorDressingImage (ActualExponent)
open D4FluxActualSingleFlavorPhysicalSelection (Slot scale scale_coeff scale_eval)
def Balanced {n:ℕ} (p:ℕ) (F:Polys n):Prop:=
  ∀d∈F.support,∀i:Fin n,weight (row d i)=p
theorem balanced_scale {n p:ℕ} {F:Polys n} (H:Balanced p F)
    (g:Fin n→ℂ) (x:Slot n→ℂ):
    eval (fun ia=>g ia.1*x ia) F=(∏i:Fin n,g i^p)*eval x F:=by
  have E:scale (fun ia=>g ia.1) F=(∏i:Fin n,g i^p) • F:=by
    ext d
    rw [scale_coeff,phase_factor,MvPolynomial.coeff_smul,smul_eq_mul]
    by_cases Z:F.coeff d=0
    · simp [Z]
    · rw [rowPhase]
      simp_rw [H d (mem_support_iff.mpr Z)]
  rw [←scale_eval,E,smul_eq_C_mul,map_mul,eval_C]
def diagonalUnit {n:ℕ} (d:Fin n→ℂ) (H:∀i,d i≠0):UnitMat n where
  val:=diagonal d
  inv:=diagonal (fun i=>(d i)⁻¹)
  val_inv:=by
    rw [diagonal_mul_diagonal]
    apply Matrix.ext;intro i j
    by_cases E:i=j
    · subst j;simp [Matrix.diagonal_apply,Matrix.one_apply,H]
    · simp [Matrix.diagonal_apply,Matrix.one_apply,E]
  inv_val:=by
    rw [diagonal_mul_diagonal]
    apply Matrix.ext;intro i j
    by_cases E:i=j
    · subst j;simp [Matrix.diagonal_apply,Matrix.one_apply,H]
    · simp [Matrix.diagonal_apply,Matrix.one_apply,E]
def ratios {n:ℕ} (z:Fin n→Fin 4→ℂ):Fin n→Fin 4→ℂ:=fun i a=>z i a/z i 0
def cartanChart {n:ℕ} (z:Fin n→Fin 4→ℂ) (h:∀i,z i 0≠0):ReferenceChart n where
  base:=diagonalUnit (fun i=>z i 0) h
  ratio:=diagonalLetters (ratios z)
  ratio_zero:=by
    apply Matrix.ext;intro i j
    by_cases E:i=j
    · subst j;simp [diagonalLetters,ratios,Matrix.diagonal_apply,Matrix.one_apply,h]
    · simp [diagonalLetters,ratios,Matrix.diagonal_apply,Matrix.one_apply,E]
theorem cartanChart_realizes {n:ℕ} (z:Fin n→Fin 4→ℂ) (h:∀i,z i 0≠0):
    realized (cartanChart z h)=diagonalLetters z:=by
  funext a
  change diagonal (fun i=>z i a/z i 0)*diagonal (fun i=>z i 0)=diagonal (fun i=>z i a)
  rw [diagonal_mul_diagonal]
  congr 1;funext i
  exact div_mul_cancel₀ _ (h i)
def localCovariant {n:ℕ} (p:ℕ) (Q:TraceExpr n) (x:ReferenceChart n):ℂ:=
  x.base.val.det^p*ratioExpr Q x.ratio
theorem local_covariance {n p:ℕ} (Q:TraceExpr n) (x:ReferenceChart n) (U W:UnitMat n):
    localCovariant p Q (gauge U W x)=U.val.det^p*W.val.det^p*localCovariant p Q x:=by
  rw [localCovariant,chart_relative_det]
  change ((U.val.det^p*W.val.det^p)*x.base.val.det^p)*
    ratioExpr Q (D4FluxActualReferenceRatioTrace.conjugateLetters U x.ratio)=_
  rw [ratioExpr_invariant,localCovariant]
  ring
theorem recover_balanced {n p:ℕ} (F:Polys n) (Q:TraceExpr n) (E:cartanExpr Q=F)
    (H:Balanced p F) (z:Fin n→Fin 4→ℂ) (h:∀i,z i 0≠0):
    localCovariant p Q (cartanChart z h)=eval (fun ia:Slot n=>z ia.1 ia.2) F:=by
  unfold localCovariant
  change (diagonal (fun i=>z i 0)).det^p*ratioExpr Q (diagonalLetters (ratios z))=_
  rw [det_diagonal,diagonal_expr,E,←Finset.prod_pow]
  have L:=balanced_scale H (fun i=>z i 0) (fun ia=>ratios z ia.1 ia.2)
  have G:(fun ia:Slot n=>z ia.1 0*ratios z ia.1 ia.2)=(fun ia=>z ia.1 ia.2):=by
    funext ia;rw [ratios,mul_comm];exact div_mul_cancel₀ _ (h ia.1)
  rw [G] at L
  exact L.symm
/-- A true relative local covariant for every balanced equal-flux
    physical Cartan polynomial. No global extension is assumed. -/
theorem complete_local_balanced_lift {n p:ℕ} (F:Polys n)
    (H:Balanced p F) (W:WeylInvariant F):
    ∃Q:TraceExpr n,
      (∀z:Fin n→Fin 4→ℂ,∀h:∀i,z i 0≠0,
        localCovariant p Q (cartanChart z h)=eval (fun ia:Slot n=>z ia.1 ia.2) F) ∧
      (∀(x:ReferenceChart n) (U W:UnitMat n),
        localCovariant p Q (gauge U W x)=U.val.det^p*W.val.det^p*localCovariant p Q x):=by
  obtain ⟨Q,E⟩:=cartan_surjective F W
  exact ⟨Q,recover_balanced F Q E H,local_covariance Q⟩
end AdS4CFT3.D4FluxActualBalancedBlockChartCovariants
#print axioms AdS4CFT3.D4FluxActualBalancedBlockChartCovariants.complete_local_balanced_lift
