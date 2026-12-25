import AdS4CFT3.D4FluxActualABJMChiralSignedReferenceChart

/-! # Complete signed equal-flux block local covariant on the true A,B chart

An arbitrary actual Weyl-invariant diagonal polynomial
of uniform signed row weight q (positive, zero or negative)
is multiplied under independent nonzero signed rescalings
by the product of g_i^q. On the invertible-A₁ reference
chart its neutral ratio polynomial has a true microscopic
trace lift; multiplying by det(reference)^q gives the exact
relative determinant character det(U)^q det(V⁻¹)^q.
The local covariant recovers the complete prescribed
diagonal polynomial exactly. At q=k m it cancels the
matched flux CS Gauss character in the stated convention.
This is a chart-local covariant on actual matrices, not
a claimed global polynomial extension or exact quantum OPE. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualABJMChiralSignedBlockCovariant
open Matrix MvPolynomial
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualSingleFlavorPhysicalSelection (Slot scale scale_coeff scale_eval)
open D4FluxActualMultiflavorResidualRing (row WeylInvariant)
open D4FluxActualABJMChiralSignedRowSelection (signedWeight signedScale exact_signed_factor)
open D4FluxActualMultiflavorBlockSemiInvariant (Mat diagonalLetters)
open D4FluxActualReferenceRatioTrace (UnitMat conjugateLetters)
open D4FluxActualNonDiagonalChartTraceLift (TraceExpr cartanExpr ratioExpr ratioExpr_invariant diagonal_expr cartan_surjective)
open D4FluxActualABJMChiralSignedReferenceChart (ChiralChart gaugeChart cartanChart signedRatios)
def UniformSigned {n:ℕ} (q:ℤ) (F:Polys n):Prop:=
  ∀d∈F.support,∀i:Fin n,signedWeight (row d i)=q
theorem uniform_signed_scale {n:ℕ} {q:ℤ} {F:Polys n} (H:UniformSigned q F)
    (g:Fin n→ℂ) (hg:∀i,g i≠0) (x:Slot n→ℂ):
    eval (fun ia=>signedScale (g ia.1) ia.2*x ia) F=(∏i:Fin n,g i^q)*eval x F:=by
  have E:scale (fun ia=>signedScale (g ia.1) ia.2) F=(∏i:Fin n,g i^q) • F:=by
    ext d
    rw [scale_coeff,exact_signed_factor g hg,MvPolynomial.coeff_smul,smul_eq_mul]
    by_cases Z:F.coeff d=0
    · simp [Z]
    · simp_rw [H d (mem_support_iff.mpr Z)]
  rw [←scale_eval,E,smul_eq_C_mul,map_mul,eval_C]
theorem actual_prod_zpow {ι:Type*} (s:Finset ι) (g:ι→ℂ) (q:ℤ):
    (∏i∈s,g i^q)=(∏i∈s,g i)^q:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | insert i s hi IH=>rw [Finset.prod_insert hi,Finset.prod_insert hi,IH,mul_zpow]
def signedCovariant {n:ℕ} (q:ℤ) (Q:TraceExpr n) (x:ChiralChart n):ℂ:=
  x.reference.val.det^q*ratioExpr Q x.ratio
theorem actual_signed_covariance {n:ℕ} (q:ℤ) (Q:TraceExpr n) (x:ChiralChart n) (U V:UnitMat n):
    signedCovariant q Q (gaugeChart U V x)=
      U.val.det^q*(↑V⁻¹:Mat n).det^q*signedCovariant q Q x:=by
  change (U.val*x.reference.val*(↑V⁻¹:Mat n)).det^q*
    ratioExpr Q (conjugateLetters V x.ratio)=_
  rw [Matrix.det_mul,Matrix.det_mul,mul_zpow,mul_zpow,ratioExpr_invariant,signedCovariant]
  ring
theorem signed_ratio_recovery {n:ℕ} (z:Fin n→Fin 4→ℂ) (h:∀i,z i 0≠0) (ia:Slot n):
    signedScale (z ia.1 0) ia.2*signedRatios z ia.1 ia.2=z ia.1 ia.2:=by
  by_cases E:ia.2.val<2
  · simp only [signedScale,signedRatios,E,ite_true]
    rw [mul_comm,div_mul_cancel₀ _ (h ia.1)]
  · simp only [signedScale,signedRatios,E,ite_false]
    rw [mul_comm (z ia.1 ia.2),←mul_assoc,inv_mul_cancel₀ (h ia.1),one_mul]
theorem actual_signed_recovery {n:ℕ} (q:ℤ) (F:Polys n) (Q:TraceExpr n) (E:cartanExpr Q=F)
    (H:UniformSigned q F) (z:Fin n→Fin 4→ℂ) (h:∀i,z i 0≠0):
    signedCovariant q Q (cartanChart z h)=eval (fun ia:Slot n=>z ia.1 ia.2) F:=by
  change (diagonal (fun i=>z i 0)).det^q*ratioExpr Q (diagonalLetters (signedRatios z))=_
  rw [det_diagonal,diagonal_expr,E,←actual_prod_zpow]
  have S:=uniform_signed_scale H (fun i=>z i 0) h (fun ia=>signedRatios z ia.1 ia.2)
  simp_rw [signed_ratio_recovery z h] at S
  exact S.symm
theorem complete_actual_signed_block_lift {n:ℕ} (q:ℤ) (F:Polys n)
    (H:UniformSigned q F) (W:WeylInvariant F):
    ∃Q:TraceExpr n,(∀z:Fin n→Fin 4→ℂ,∀h:∀i,z i 0≠0,
        signedCovariant q Q (cartanChart z h)=eval (fun ia:Slot n=>z ia.1 ia.2) F)∧
      (∀(x:ChiralChart n) (U V:UnitMat n),
        signedCovariant q Q (gaugeChart U V x)=U.val.det^q*(↑V⁻¹:Mat n).det^q*signedCovariant q Q x):=by
  obtain ⟨Q,E⟩:=cartan_surjective F W
  exact ⟨Q,actual_signed_recovery q F Q E H,actual_signed_covariance q Q⟩
end AdS4CFT3.D4FluxActualABJMChiralSignedBlockCovariant
#print axioms AdS4CFT3.D4FluxActualABJMChiralSignedBlockCovariant.complete_actual_signed_block_lift
