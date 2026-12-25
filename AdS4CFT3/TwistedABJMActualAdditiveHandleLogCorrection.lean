import AdS4CFT3.TwistedABJMActualPrincipalAdditiveDerivative
import AdS4CFT3.TwistedABJMActualPrincipalVacuumActivity
import AdS4CFT3.TwistedABJMActualSharpPreconditionedDeterminant
import AdS4CFT3.TwistedABJMActualHandleLogFactorStability
/-! # Exact ordinary-handle correction from the genuine additive residual

In the strict principal strip the original multiplicative rows are
exponentials of the exact additive rows. Subtracting the integer
Bethe RHS leaves their real parts unchanged. Thus the ordinary
off-shell determinant differs from the additive log-J determinant
in log modulus by exactly Σ Re(F_add). This is bounded by 2Nε_add,
and vanishes at an actual solution of the specified label. Applying
the sharp no-factorial determinant bound to the same constructed
additive preconditioner, and restoring original radial, chiral and
Weyl factors, yields a finite genuine handle correction. This
supports fixed-label candidate pressure transfer on N√N scale
without treating the off-shell ordinary determinant as log J.
-/
noncomputable section
open scoped Classical NNReal Topology Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Matrix
variable {N k:ℕ}

theorem actual_principal_diagonal_row_log_norm(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)
    (n:CoeffIndex N→ℤ)(l:CoeffPoint N)(H:actualPrincipalCartanStrip θ l)(u:CoeffIndex N):
    ‖diagonalRows k (Complex.exp η) (actualPhysicalAngleFugacity θ) (lowerTuple (actualExpCartanLogPoint l))
      (upperTuple (actualExpCartanLogPoint l)) u‖=Real.exp (actualPrincipalAdditiveResidual k η θ n l u).re:=by
  have E:diagonalRows k (Complex.exp η) (actualPhysicalAngleFugacity θ) (lowerTuple (actualExpCartanLogPoint l))
      (upperTuple (actualExpCartanLogPoint l)) u=
      trueRows k (Complex.exp η) (actualPhysicalAngleFugacity θ) (actualExpCartanLogPoint l) u:=by
    cases u <;>rfl
  rw [E,←actual_principal_cartan_log_exponential k η θ l H u,Complex.norm_exp]
  congr 1
  simp [actualPrincipalAdditiveResidual,Complex.sub_re,Complex.mul_re,Complex.mul_im]

theorem actual_principal_original_log_det_nonzero(hk:0<k)(θ:Fin 4→ℝ)(l:CoeffPoint N)
    (H:actualPrincipalCartanStrip θ l):
    (originalLogJacobian (k:ℂ) (actualPhysicalAngleFugacity θ) (lowerTuple (actualExpCartanLogPoint l))
      (upperTuple (actualExpCartanLogPoint l))).det≠0:=
  actual_principal_strip_original_log_det_nonzero hk θ l H

private theorem actual_det_diagonal_decEq_irrel {I:Type*}[Fintype I]
    (d:I→ℂ)(e1 e2:DecidableEq I):
    @Matrix.det I e1 inferInstance ℂ inferInstance (@Matrix.diagonal I ℂ e2 inferInstance d)=∏i,d i:=by
  have h:e2=e1:=Subsingleton.elim _ _
  subst e2
  exact @Matrix.det_diagonal I e1 inferInstance ℂ inferInstance d

attribute [local irreducible] actualPrincipalAdditiveResidual actualPhysicalAngleFugacity actualExpCartanLogPoint tangentEdge in
set_option maxHeartbeats 500000 in
theorem actual_principal_ordinary_logdet_decomposition(hk:0<k)(η:ℂ)(θ:Fin 4→ℝ)
    (n:CoeffIndex N→ℤ)(l:CoeffPoint N)(H:actualPrincipalCartanStrip θ l):
    Real.log ‖(originalJacobian k (Complex.exp η) (actualPhysicalAngleFugacity θ)
        (lowerTuple (actualExpCartanLogPoint l)) (upperTuple (actualExpCartanLogPoint l))).det‖=
      Real.log ‖(originalLogJacobian (k:ℂ) (actualPhysicalAngleFugacity θ)
        (lowerTuple (actualExpCartanLogPoint l)) (upperTuple (actualExpCartanLogPoint l))).det‖+
      ∑u:CoeffIndex N,(actualPrincipalAdditiveResidual k η θ n l u).re:=by
  let F:=actualPrincipalAdditiveResidual k η θ n l
  let Y:=actualPhysicalAngleFugacity θ
  let z:=actualExpCartanLogPoint l
  let J:=originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)
  let rows:=diagonalRows k (Complex.exp η) Y (lowerTuple z) (upperTuple z)
  have Nrm:‖∏u:CoeffIndex N,rows u‖=Real.exp (∑u:CoeffIndex N,(F u).re):=by
    rw [norm_prod,Real.exp_sum]
    exact prod_congr rfl (fun u _=>actual_principal_diagonal_row_log_norm k η θ n l H u)
  have Jn:J.det≠0:=actual_principal_original_log_det_nonzero hk θ l H
  rw [originalJacobian,Matrix.det_mul]
  rw [actual_det_diagonal_decEq_irrel,norm_mul]
  change Real.log (‖∏u:CoeffIndex N,rows u‖*‖J.det‖)=Real.log ‖J.det‖+∑u:CoeffIndex N,(F u).re
  rw [Nrm,Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr Jn),Real.log_exp]
  ring

theorem actual_principal_additive_row_real_sum_bound(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)
    (n:CoeffIndex N→ℤ)(l:CoeffPoint N){ε:ℝ}
    (E:‖actualPrincipalAdditiveResidual k η θ n l‖≤ε):
    |∑u:CoeffIndex N,(actualPrincipalAdditiveResidual k η θ n l u).re|≤2*(N:ℝ)*ε:=by
  let F:=actualPrincipalAdditiveResidual k η θ n l
  change |∑u:CoeffIndex N,(F u).re|≤_
  calc
    _≤∑u:CoeffIndex N,|(F u).re|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑_:CoeffIndex N,ε:=sum_le_sum fun u _=>
      ((Complex.abs_re_le_norm _).trans (norm_le_pi_norm F u)).trans E
    _=_:=by
      simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_sum,Fintype.card_fin]
      push_cast
      ring

theorem actual_additive_preconditioned_log_matrix_near_id(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)
    (n:CoeffIndex N→ℤ)(l:CoeffPoint N)(H:actualPrincipalCartanStrip θ l)
    (B:CoeffPoint N→L[ℂ]CoeffPoint N){c:ℝ≥0}
    (Q:‖ContinuousLinearMap.id ℂ (CoeffPoint N)-B.comp
      (fderiv ℂ (actualPrincipalAdditiveResidual k η θ n) l)‖₊≤c)
    (w:CoeffPoint N):
    ‖w-(actualPreconditionerMatrix B*originalLogJacobian (k:ℂ) (actualPhysicalAngleFugacity θ)
      (lowerTuple (actualExpCartanLogPoint l)) (upperTuple (actualExpCartanLogPoint l))).mulVec w‖≤(c:ℝ)*‖w‖:=by
  let D:=fderiv ℂ (actualPrincipalAdditiveResidual k η θ n) l
  let A:=ContinuousLinearMap.id ℂ (CoeffPoint N)-B.comp D
  have E:‖A‖≤(c:ℝ):=Q
  have W:A w=w-(actualPreconditionerMatrix B*originalLogJacobian (k:ℂ) (actualPhysicalAngleFugacity θ)
      (lowerTuple (actualExpCartanLogPoint l)) (upperTuple (actualExpCartanLogPoint l))).mulVec w:=by
    rw [←Matrix.mulVec_mulVec,actual_preconditioner_matrix_action]
    change w-B (D w)=_
    rw [show D w=actualLogJacobianAction k (actualPhysicalAngleFugacity θ) (actualExpCartanLogPoint l) w from
      actual_principal_additive_fderiv_action k η θ n l w H]
    rfl
  rw [←W]
  exact (A.le_opNorm w).trans (mul_le_mul_of_nonneg_right E (norm_nonneg _))

theorem actual_additive_preconditioned_logdet_shift(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)
    (n:CoeffIndex N→ℤ)(l w:CoeffPoint N)(H:actualPrincipalCartanStrip θ l)(W:actualPrincipalCartanStrip θ w)
    (B:CoeffPoint N→L[ℂ]CoeffPoint N){c:ℝ≥0}(c1:c<1)
    (Ql:‖ContinuousLinearMap.id ℂ (CoeffPoint N)-B.comp (fderiv ℂ (actualPrincipalAdditiveResidual k η θ n) l)‖₊≤c)
    (Qw:‖ContinuousLinearMap.id ℂ (CoeffPoint N)-B.comp (fderiv ℂ (actualPrincipalAdditiveResidual k η θ n) w)‖₊≤c):
    |Real.log ‖(originalLogJacobian (k:ℂ) (actualPhysicalAngleFugacity θ) (lowerTuple (actualExpCartanLogPoint w))
        (upperTuple (actualExpCartanLogPoint w))).det‖-
      Real.log ‖(originalLogJacobian (k:ℂ) (actualPhysicalAngleFugacity θ) (lowerTuple (actualExpCartanLogPoint l))
        (upperTuple (actualExpCartanLogPoint l))).det‖|≤2*(N:ℝ)*(Real.log (1+(c:ℝ))-Real.log (1-(c:ℝ))):=by
  let P:=actualPreconditionerMatrix B
  let Y:=actualPhysicalAngleFugacity θ
  let Jl:=originalLogJacobian (k:ℂ) Y (lowerTuple (actualExpCartanLogPoint l)) (upperTuple (actualExpCartanLogPoint l))
  let Jw:=originalLogJacobian (k:ℂ) Y (lowerTuple (actualExpCartanLogPoint w)) (upperTuple (actualExpCartanLogPoint w))
  have c1r:(c:ℝ)<1:=by exact_mod_cast c1
  obtain ⟨Nl,Ll,Ul⟩:=matrix_near_identity_log_det_bounds_sharp (P*Jl) c.coe_nonneg c1r
    (actual_additive_preconditioned_log_matrix_near_id k η θ n l H B Ql)
  obtain ⟨Nw,Lw,Uw⟩:=matrix_near_identity_log_det_bounds_sharp (P*Jw) c.coe_nonneg c1r
    (actual_additive_preconditioned_log_matrix_near_id k η θ n w W B Qw)
  rw [Matrix.det_mul] at Nl Nw
  obtain ⟨Np,Njl⟩:=mul_ne_zero_iff.mp Nl
  have Njw:Jw.det≠0:=(mul_ne_zero_iff.mp Nw).2
  have card:Fintype.card (CoeffIndex N)=2*N:=by simp [CoeffIndex];omega
  rw [card,Matrix.det_mul,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr Np) (norm_ne_zero_iff.mpr Njl)] at Ll Ul
  rw [card,Matrix.det_mul,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr Np) (norm_ne_zero_iff.mpr Njw)] at Lw Uw
  push_cast at Ll Ul Lw Uw
  change |Real.log ‖Jw.det‖-Real.log ‖Jl.det‖|≤_
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem actual_additive_original_det_shift_to_root(hk:0<k)(η:ℂ)(θ:Fin 4→ℝ)
    (n:CoeffIndex N→ℤ)(l w:CoeffPoint N)(H:actualPrincipalCartanStrip θ l)(W:actualPrincipalCartanStrip θ w)
    (F:actualPrincipalIntegerLabel k η θ w n)
    {ε:ℝ}(E:‖actualPrincipalAdditiveResidual k η θ n l‖≤ε)
    (B:CoeffPoint N→L[ℂ]CoeffPoint N){c:ℝ≥0}(c1:c<1)
    (Ql:‖ContinuousLinearMap.id ℂ (CoeffPoint N)-B.comp (fderiv ℂ (actualPrincipalAdditiveResidual k η θ n) l)‖₊≤c)
    (Qw:‖ContinuousLinearMap.id ℂ (CoeffPoint N)-B.comp (fderiv ℂ (actualPrincipalAdditiveResidual k η θ n) w)‖₊≤c):
    |Real.log ‖(originalJacobian k (Complex.exp η) (actualPhysicalAngleFugacity θ) (lowerTuple (actualExpCartanLogPoint w))
        (upperTuple (actualExpCartanLogPoint w))).det‖-
      Real.log ‖(originalJacobian k (Complex.exp η) (actualPhysicalAngleFugacity θ) (lowerTuple (actualExpCartanLogPoint l))
        (upperTuple (actualExpCartanLogPoint l))).det‖|≤
      2*(N:ℝ)*(Real.log (1+(c:ℝ))-Real.log (1-(c:ℝ)))+2*(N:ℝ)*ε:=by
  rw [actual_principal_ordinary_logdet_decomposition hk η θ n w W,
    actual_principal_ordinary_logdet_decomposition hk η θ n l H,
    (actual_principal_additive_residual_zero_iff k η θ n w).mpr F]
  simp only [Pi.zero_apply,Complex.zero_re,sum_const_zero,add_zero]
  let Jl:=originalLogJacobian (k:ℂ) (actualPhysicalAngleFugacity θ)
      (lowerTuple (actualExpCartanLogPoint l)) (upperTuple (actualExpCartanLogPoint l))
  let Jw:=originalLogJacobian (k:ℂ) (actualPhysicalAngleFugacity θ)
      (lowerTuple (actualExpCartanLogPoint w)) (upperTuple (actualExpCartanLogPoint w))
  let R:=∑u:CoeffIndex N,(actualPrincipalAdditiveResidual k η θ n l u).re
  change |Real.log ‖Jw.det‖-(Real.log ‖Jl.det‖+R)|≤_
  rw [show Real.log ‖Jw.det‖-(Real.log ‖Jl.det‖+R)=(Real.log ‖Jw.det‖-Real.log ‖Jl.det‖)-R by ring]
  exact (abs_sub _ _).trans (add_le_add (actual_additive_preconditioned_logdet_shift k η θ n l w H W B c1 Ql Qw)
    (actual_principal_additive_row_real_sum_bound k η θ n l E))

#print axioms actual_principal_ordinary_logdet_decomposition
#print axioms actual_additive_original_det_shift_to_root
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
