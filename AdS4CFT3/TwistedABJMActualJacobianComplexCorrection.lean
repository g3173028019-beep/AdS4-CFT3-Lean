import AdS4CFT3.TwistedABJMComplexDeterminantPhaseStability
import AdS4CFT3.TwistedABJMActualPreconditionedDeterminantComparison
/-! # Original microscopic complex determinant-ratio correction

If the center preconditioned actual derivative P_l=B J_l has
identity defect ≤c<1 and the actual original derivative difference
has norm ≤K, then Q=P_w P_l⁻¹ differs from identity by at most
δ=||B||K/(1−c) in the true sup action norm. Its determinant is
exactly det J_w/det J_l, because the same det B cancels.
The characteristic-root product bound yields
  |det J_w/det J_l−1|≤(1+δ)^(2N)−1.
This is complex phase-sensitive correction, not merely pressure
modulus comparison. It is useful if the actual rank-wise derivative
variation is small enough to give Nδ→0.
-/
noncomputable section
open scoped Classical Matrix Topology NNReal
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Matrix Complex
variable {N k:ℕ}{τ:ℂ}{Y:Flavors}

theorem actual_original_jacobian_complex_ratio_correction(ny:∀a,Y a≠0)
    (l w:CoeffPoint N)(R:actualLogChartRegular Y l)(W:actualLogChartRegular Y w)
    (B:CoeffPoint N→L[ℂ]CoeffPoint N){c:ℝ≥0}(c1:c<1)
    (Ql:‖ContinuousLinearMap.id ℂ (CoeffPoint N)-B.comp
      (fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l)‖₊≤c)
    {K:ℝ}(K0:0≤K)(D:‖fderiv ℂ (actualLogMultiplicativeResidual k τ Y) w-
      fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l‖≤K):
    ‖(originalJacobian k τ Y (lowerTuple (actualExpCartanLogPoint w)) (upperTuple (actualExpCartanLogPoint w))).det/
      (originalJacobian k τ Y (lowerTuple (actualExpCartanLogPoint l)) (upperTuple (actualExpCartanLogPoint l))).det-1‖≤
      (1+‖B‖*K/(1-(c:ℝ)))^(2*N)-1:=by
  let P:=actualPreconditionerMatrix B
  let Jl:=originalJacobian k τ Y (lowerTuple (actualExpCartanLogPoint l)) (upperTuple (actualExpCartanLogPoint l))
  let Jw:=originalJacobian k τ Y (lowerTuple (actualExpCartanLogPoint w)) (upperTuple (actualExpCartanLogPoint w))
  let A:=P*Jl
  let A':=P*Jw
  let δ:ℝ:=‖B‖*K/(1-(c:ℝ))
  have c1r:(c:ℝ)<1:=by exact_mod_cast c1
  have cp:0<1-(c:ℝ):=sub_pos.mpr c1r
  have H:=matrix_sup_action_near_identity_bounds A c.coe_nonneg c1r
    (actual_preconditioned_matrix_near_identity ny l R B Ql)
  have AU:=Matrix.mulVec_injective_iff_isUnit.mp H.2.2
  have Det:IsUnit A.det:=(Matrix.isUnit_iff_isUnit_det A).mp AU
  have nz:A.det≠0:=isUnit_iff_ne_zero.mp Det
  have Pn:P.det≠0∧Jl.det≠0:=mul_ne_zero_iff.mp (by simpa only [A,Matrix.det_mul] using nz)
  have AI(v:CoeffPoint N):‖A⁻¹.mulVec v‖≤‖v‖/(1-(c:ℝ)):=by
    have G:=H.2.1 (A⁻¹.mulVec v)
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ Det,Matrix.one_mulVec] at G
    rw [le_div_iff₀ cp]
    linarith
  let Δ:=fderiv ℂ (actualLogMultiplicativeResidual k τ Y) w-fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l
  have DN:‖Δ‖≤K:=D
  have E(v:CoeffPoint N):‖A.mulVec v-A'.mulVec v‖≤‖B‖*K*‖v‖:=by
    change ‖(P*Jl).mulVec v-(P*Jw).mulVec v‖≤_
    rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,actual_preconditioner_matrix_action,
      actual_preconditioner_matrix_action,←map_sub]
    have T:Jl.mulVec v-Jw.mulVec v= -(Δ v):=by
      dsimp [Δ]
      change _= -(fderiv ℂ (actualLogMultiplicativeResidual k τ Y) w v-
        fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l v)
      rw [actual_log_multiplicative_residual_fderiv_apply ny w v W,
        actual_log_multiplicative_residual_fderiv_apply ny l v R]
      abel
    rw [T,map_neg,norm_neg]
    calc
      _≤‖B‖*‖Δ v‖:=B.le_opNorm _
      _≤‖B‖*(K*‖v‖):=mul_le_mul_of_nonneg_left ((Δ.le_opNorm v).trans
        (mul_le_mul_of_nonneg_right DN (norm_nonneg _))) (norm_nonneg _)
      _=_:=by ring
  have Q(v:CoeffPoint N):‖v-(A'*A⁻¹).mulVec v‖≤δ*‖v‖:=by
    have F:A.mulVec (A⁻¹.mulVec v)=v:=by
      rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ Det,Matrix.one_mulVec]
    rw [←Matrix.mulVec_mulVec]
    rw [show v-A'.mulVec (A⁻¹.mulVec v)=
      A.mulVec (A⁻¹.mulVec v)-A'.mulVec (A⁻¹.mulVec v) by rw [F]]
    exact (E (A⁻¹.mulVec v)).trans ((mul_le_mul_of_nonneg_left (AI v) (mul_nonneg (norm_nonneg B) K0)).trans_eq
      (by dsimp [δ];ring))
  have T:=matrix_complex_determinant_near_identity (A'*A⁻¹) (show 0≤δ by dsimp [δ];positivity) Q
  have F:A⁻¹.det=A.det⁻¹:=by
    have E:=Matrix.det_nonsing_inv_mul_det A Det
    exact (mul_eq_one_iff_eq_inv₀ nz).mp E
  have E:(A'*A⁻¹).det=Jw.det/Jl.det:=by
    rw [Matrix.det_mul,F,show A.det=P.det*Jl.det from Matrix.det_mul _ _,
      show A'.det=P.det*Jw.det from Matrix.det_mul _ _]
    field_simp [Pn.1,Pn.2] <;> ring
  rw [E] at T
  have card:Fintype.card (CoeffIndex N)=2*N:=by simp [CoeffIndex];omega
  rw [card] at T
  exact T

#print axioms actual_original_jacobian_complex_ratio_correction
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
