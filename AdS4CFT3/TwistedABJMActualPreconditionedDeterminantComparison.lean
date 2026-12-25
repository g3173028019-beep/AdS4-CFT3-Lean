import AdS4CFT3.TwistedABJMPreconditionedDeterminantNormBound
import AdS4CFT3.TwistedABJMActualFiniteCandidateCertificate
/-! # Actual determinant log-stability with a common preconditioner

Compare genuine off-shell original Jacobians at two regular log points.
If both preconditioned derivatives have uniform sup-norm identity defect
≤c<1 for the SAME preconditioner B, both Jacobians and B are invertible.
Factoring det(B J)=det(B)det(J) cancels det(B) exactly in the difference
of log moduli. The finite bound is
  |log|det J(w)|−log|det J(l)||≤
     2 log((2N)!)+2N [log(1+c)−log(1−c)].
This conservative O(N log N) determinant correction is subleading at
the N√N physical pressure scale for fixed c. It needs no guessed
spectral distribution or Hermitian property and holds off shell.
-/
noncomputable section
open scoped Classical Matrix Topology NNReal
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Matrix Complex
variable {N k:ℕ}{τ:ℂ}{Y:Flavors}

def actualPreconditionerMatrix(B:CoeffPoint N→L[ℂ]CoeffPoint N):Matrix (CoeffIndex N) (CoeffIndex N) ℂ:=
  B.toLinearMap.toMatrix'

theorem actual_preconditioner_matrix_action(B:CoeffPoint N→L[ℂ]CoeffPoint N)(w:CoeffPoint N):
    (actualPreconditionerMatrix B).mulVec w=B w:=
  LinearMap.toMatrix'_mulVec B.toLinearMap w

theorem actual_preconditioned_matrix_near_identity(ny:∀a,Y a≠0)
    (l:CoeffPoint N)(R:actualLogChartRegular Y l)(B:CoeffPoint N→L[ℂ]CoeffPoint N)
    {c:ℝ≥0}(Q:‖ContinuousLinearMap.id ℂ (CoeffPoint N)-B.comp
      (fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l)‖₊≤c)
    (w:CoeffPoint N):
    ‖w-(actualPreconditionerMatrix B*originalJacobian k τ Y
      (lowerTuple (actualExpCartanLogPoint l)) (upperTuple (actualExpCartanLogPoint l))).mulVec w‖≤
      (c:ℝ)*‖w‖:=by
  let D:=fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l
  let A:=ContinuousLinearMap.id ℂ (CoeffPoint N)-B.comp D
  have E:‖A‖≤(c:ℝ):=Q
  have W:A w=w-(actualPreconditionerMatrix B*originalJacobian k τ Y
      (lowerTuple (actualExpCartanLogPoint l)) (upperTuple (actualExpCartanLogPoint l))).mulVec w:=by
    rw [←Matrix.mulVec_mulVec,actual_preconditioner_matrix_action]
    change w-B (D w)=_
    rw [show D w=(originalJacobian k τ Y (lowerTuple (actualExpCartanLogPoint l))
      (upperTuple (actualExpCartanLogPoint l))).mulVec w from
      actual_log_multiplicative_residual_fderiv_apply ny l w R]
  rw [←W]
  exact (A.le_opNorm w).trans (mul_le_mul_of_nonneg_right E (norm_nonneg _))

theorem matrix_near_identity_log_det_bounds {I:Type*}[Fintype I][DecidableEq I]
    (A:Matrix I I ℂ){c:ℝ}(c0:0≤c)(c1:c<1)
    (Q:∀w:I→ℂ,‖w-A.mulVec w‖≤c*‖w‖):
    A.det≠0∧
    (Fintype.card I:ℝ)*Real.log (1-(c:ℝ))-Real.log (Nat.factorial (Fintype.card I):ℝ)≤Real.log ‖A.det‖∧
    Real.log ‖A.det‖≤Real.log (Nat.factorial (Fintype.card I):ℝ)+(Fintype.card I:ℝ)*Real.log (1+(c:ℝ)):=by
  obtain ⟨nz,L,U⟩:=matrix_sup_action_near_identity_det_bounds A c0 c1 Q
  have F:0<(Nat.factorial (Fintype.card I):ℝ):=by exact_mod_cast Nat.factorial_pos (Fintype.card I)
  have D:0<1-c:=sub_pos.mpr c1
  have C:0<1+c:=by linarith
  refine ⟨nz,?_,?_⟩
  · have H:=Real.log_le_log (div_pos (pow_pos D _) F) L
    rw [Real.log_div (pow_ne_zero _ D.ne') F.ne',Real.log_pow] at H
    exact H
  · have H:=Real.log_le_log (norm_pos_iff.mpr nz) U
    rw [Real.log_mul F.ne' (pow_ne_zero _ C.ne'),Real.log_pow] at H
    exact H

theorem actual_preconditioned_original_log_det_comparison(ny:∀a,Y a≠0)
    (l w:CoeffPoint N)(R:actualLogChartRegular Y l)(W:actualLogChartRegular Y w)
    (B:CoeffPoint N→L[ℂ]CoeffPoint N){c:ℝ≥0}(c1:c<1)
    (Ql:‖ContinuousLinearMap.id ℂ (CoeffPoint N)-B.comp
      (fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l)‖₊≤c)
    (Qw:‖ContinuousLinearMap.id ℂ (CoeffPoint N)-B.comp
      (fderiv ℂ (actualLogMultiplicativeResidual k τ Y) w)‖₊≤c):
    |Real.log ‖(originalJacobian k τ Y (lowerTuple (actualExpCartanLogPoint w))
        (upperTuple (actualExpCartanLogPoint w))).det‖-
      Real.log ‖(originalJacobian k τ Y (lowerTuple (actualExpCartanLogPoint l))
        (upperTuple (actualExpCartanLogPoint l))).det‖|≤
      2*Real.log (Nat.factorial (2*N):ℝ)+2*(N:ℝ)*(Real.log (1+(c:ℝ))-Real.log (1-(c:ℝ))):=by
  let P:=actualPreconditionerMatrix B
  let Jl:=originalJacobian k τ Y (lowerTuple (actualExpCartanLogPoint l)) (upperTuple (actualExpCartanLogPoint l))
  let Jw:=originalJacobian k τ Y (lowerTuple (actualExpCartanLogPoint w)) (upperTuple (actualExpCartanLogPoint w))
  have c1r:(c:ℝ)<1:=by exact_mod_cast c1
  obtain ⟨Nl,Ll,Ul⟩:=matrix_near_identity_log_det_bounds (P*Jl) c.coe_nonneg c1r
    (actual_preconditioned_matrix_near_identity ny l R B Ql)
  obtain ⟨Nw,Lw,Uw⟩:=matrix_near_identity_log_det_bounds (P*Jw) c.coe_nonneg c1r
    (actual_preconditioned_matrix_near_identity ny w W B Qw)
  rw [Matrix.det_mul] at Nl Nw
  obtain ⟨Np,Njl⟩:=mul_ne_zero_iff.mp Nl
  have Njw: Jw.det≠0:=(mul_ne_zero_iff.mp Nw).2
  have card:Fintype.card (CoeffIndex N)=2*N:=by simp [CoeffIndex];omega
  rw [card,Matrix.det_mul,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr Np) (norm_ne_zero_iff.mpr Njl)] at Ll Ul
  rw [card,Matrix.det_mul,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr Np) (norm_ne_zero_iff.mpr Njw)] at Lw Uw
  push_cast at Ll Ul Lw Uw
  change |Real.log ‖Jw.det‖-Real.log ‖Jl.det‖|≤_
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms actual_preconditioned_original_log_det_comparison
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
