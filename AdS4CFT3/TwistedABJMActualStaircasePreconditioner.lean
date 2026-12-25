import AdS4CFT3.TwistedABJMActualStaircaseInverse
import AdS4CFT3.TwistedABJMActualMixedCandidateRootCertificate
/-! # Construct the physical residual preconditioner from local dissipativity

The previous exact graph estimate controls the centered log Jacobian.
The actual CS mean reduction then controls both uniform modes, with
measured row/column fluctuation budget μ. At an approximate candidate,
the derivative of the genuine multiplicative residual is diag(row) J,
not J itself. A residual norm ε<1 gives row modulus ≥1−ε.
Inverting this *off-shell derivative* is consequently possible and its
operator norm is bounded explicitly, with no inverse-map hypothesis.
-/
noncomputable section
open scoped Classical Matrix Topology NNReal
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Matrix Metric Set
variable {m k:ℕ}{τ:ℂ}{Y:Flavors}

def actualStaircaseTransverseConstant(N:ℕ)(d:ℝ):ℝ:=32*(N:ℝ)^3/d

def actualStaircaseFullInverseConstant(N k:ℕ)(d μ a:ℝ):ℝ:=
  let A:=actualStaircaseTransverseConstant N d
  A*(2+2*μ/k)+2/k+(1+2*a/k+2*μ*A*(2+2*μ/k))/k

theorem actual_staircase_full_constant_nonnegative(N k:ℕ){d μ a:ℝ}
    (d0:0<d)(μ0:0≤μ)(a0:0≤a):0≤actualStaircaseFullInverseConstant N k d μ a:=by
  unfold actualStaircaseFullInverseConstant actualStaircaseTransverseConstant
  positivity

theorem actual_staircase_full_inverse_action(hk:0<k)(Y:Flavors)(z w:CoeffPoint (m+1))
    {d μ:ℝ}(d0:0<d)(μ0:0≤μ)(H:actualStaircaseMargin Y z d)
    (R:∀i,‖actualTangentEdgeRowSum Y z i-actualTangentEdgeAverage Y z‖≤μ)
    (C:∀j,‖actualTangentEdgeColumnSum Y z j-actualTangentEdgeAverage Y z‖≤μ):
    ‖w‖≤actualStaircaseFullInverseConstant (m+1) k d μ ‖actualTangentEdgeAverage Y z‖*
      ‖actualLogJacobianAction k Y z w‖:=by
  exact actual_original_inverse_reduction_by_row_fluctuations (by omega) hk Y z w _ rfl
    (by unfold actualStaircaseTransverseConstant;positivity) μ0 R C
    (actual_staircase_transverse_inverse k Y z d0 H)

theorem actual_offshell_residual_derivative_rows
    (ny:∀a,Y a≠0)(l w:CoeffPoint (m+1))(R:actualLogChartRegular Y l)(u:CoeffIndex (m+1)):
    (fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l w) u=
      trueRows k τ Y (actualExpCartanLogPoint l) u*
        actualLogJacobianAction k Y (actualExpCartanLogPoint l) w u:=by
  rw [actual_log_multiplicative_residual_fderiv_apply ny l w R]
  exact actual_original_offshell_action (actualExpCartanLogPoint l) w u

theorem actual_residual_row_modulus_lower(k:ℕ)(τ:ℂ)(Y:Flavors)(l:CoeffPoint (m+1))
    {ε:ℝ}(E:‖actualLogMultiplicativeResidual k τ Y l‖≤ε)(u:CoeffIndex (m+1)):
    1-ε≤‖trueRows k τ Y (actualExpCartanLogPoint l) u‖:=by
  let a:=trueRows k τ Y (actualExpCartanLogPoint l) u
  have S:‖a-1‖≤ε:=(norm_le_pi_norm (actualLogMultiplicativeResidual k τ Y l) u).trans E
  have B:1≤‖a‖+‖a-1‖:=by
    calc
      _=‖a-(a-1)‖:=by rw [show a-(a-1)=1 by ring,norm_one]
      _≤_:=norm_sub_le _ _
  change _≤‖a‖
  linarith

theorem actual_offshell_log_action_bound_by_residual(ny:∀a,Y a≠0)
    (l w:CoeffPoint (m+1))(R:actualLogChartRegular Y l)
    {ε:ℝ}(ε1:ε<1)(E:‖actualLogMultiplicativeResidual k τ Y l‖≤ε):
    ‖actualLogJacobianAction k Y (actualExpCartanLogPoint l) w‖≤
      ‖fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l w‖/(1-ε):=by
  let J:=actualLogJacobianAction k Y (actualExpCartanLogPoint l) w
  let D:=fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l w
  change ‖J‖≤‖D‖/(1-ε)
  apply (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) (sub_pos.mpr ε1).le)).mpr
  intro u
  rw [le_div_iff₀ (sub_pos.mpr ε1),mul_comm]
  calc
    _≤‖trueRows k τ Y (actualExpCartanLogPoint l) u‖*‖J u‖:=
      mul_le_mul_of_nonneg_right (actual_residual_row_modulus_lower k τ Y l E u) (norm_nonneg _)
    _=‖D u‖:=by rw [show D u=trueRows k τ Y (actualExpCartanLogPoint l) u*J u from
      actual_offshell_residual_derivative_rows ny l w R u,norm_mul]
    _≤‖D‖:=norm_le_pi_norm _ _

def actualStaircaseResidualInverseConstant(k:ℕ)(Y:Flavors)(l:CoeffPoint (m+1))
    (d μ ε:ℝ):ℝ:=
  actualStaircaseFullInverseConstant (m+1) k d μ ‖actualTangentEdgeAverage Y (actualExpCartanLogPoint l)‖/(1-ε)

theorem actual_staircase_residual_inverse_bound(hk:0<k)(ny:∀a,Y a≠0)(l:CoeffPoint (m+1))
    (Reg:actualLogChartRegular Y l){d μ ε:ℝ}(d0:0<d)(μ0:0≤μ)(ε1:ε<1)
    (H:actualStaircaseMargin Y (actualExpCartanLogPoint l) d)
    (R:∀i,‖actualTangentEdgeRowSum Y (actualExpCartanLogPoint l) i-
      actualTangentEdgeAverage Y (actualExpCartanLogPoint l)‖≤μ)
    (C:∀j,‖actualTangentEdgeColumnSum Y (actualExpCartanLogPoint l) j-
      actualTangentEdgeAverage Y (actualExpCartanLogPoint l)‖≤μ)
    (E:‖actualLogMultiplicativeResidual k τ Y l‖≤ε)(w:CoeffPoint (m+1)):
    ‖w‖≤actualStaircaseResidualInverseConstant k Y l d μ ε*
      ‖fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l w‖:=by
  let z:=actualExpCartanLogPoint l
  let A:=actualStaircaseFullInverseConstant (m+1) k d μ ‖actualTangentEdgeAverage Y z‖
  have A0:0≤A:=actual_staircase_full_constant_nonnegative _ _ d0 μ0 (norm_nonneg _)
  calc
    _≤A*‖actualLogJacobianAction k Y z w‖:=actual_staircase_full_inverse_action hk Y z w d0 μ0 H R C
    _≤A*(‖fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l w‖/(1-ε)):=
      mul_le_mul_of_nonneg_left (actual_offshell_log_action_bound_by_residual ny l w Reg ε1 E) A0
    _=_:=by unfold actualStaircaseResidualInverseConstant;dsimp [A,z];ring

theorem actual_staircase_construct_residual_preconditioner(hk:0<k)(ny:∀a,Y a≠0)
    (l:CoeffPoint (m+1))(Reg:actualLogChartRegular Y l){d μ ε:ℝ}
    (d0:0<d)(μ0:0≤μ)(ε1:ε<1)
    (H:actualStaircaseMargin Y (actualExpCartanLogPoint l) d)
    (R:∀i,‖actualTangentEdgeRowSum Y (actualExpCartanLogPoint l) i-
      actualTangentEdgeAverage Y (actualExpCartanLogPoint l)‖≤μ)
    (C:∀j,‖actualTangentEdgeColumnSum Y (actualExpCartanLogPoint l) j-
      actualTangentEdgeAverage Y (actualExpCartanLogPoint l)‖≤μ)
    (E:‖actualLogMultiplicativeResidual k τ Y l‖≤ε):
    ∃B:CoeffPoint (m+1)→L[ℂ]CoeffPoint (m+1),
      Function.Injective B∧
      B.comp (fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l)=ContinuousLinearMap.id ℂ _∧
      ‖B‖≤actualStaircaseResidualInverseConstant k Y l d μ ε:=by
  let D:=fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l
  let A:=actualStaircaseResidualInverseConstant k Y l d μ ε
  have A0:0≤A:=div_nonneg (actual_staircase_full_constant_nonnegative _ _ d0 μ0 (norm_nonneg _))
    (sub_pos.mpr ε1).le
  have P(w:CoeffPoint (m+1)):‖w‖≤A*‖D w‖:=
    actual_staircase_residual_inverse_bound hk ny l Reg d0 μ0 ε1 H R C E w
  have inj:Function.Injective D:=by
    intro x y T
    have V:=P (x-y)
    rw [map_sub,T,sub_self,norm_zero,mul_zero] at V
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm V (norm_nonneg _)))
  have bij:Function.Bijective D.toLinearMap:=⟨inj,LinearMap.surjective_of_injective inj⟩
  let F:CoeffPoint (m+1)≃L[ℂ]CoeffPoint (m+1):=
    (LinearEquiv.ofBijective D.toLinearMap bij).toContinuousLinearEquiv
  let B:=F.symm.toContinuousLinearMap
  have FD(w:CoeffPoint (m+1)):F w=D w:=rfl
  have BC:B.comp D=ContinuousLinearMap.id ℂ _:=by
    apply ContinuousLinearMap.ext
    intro w
    change F.symm (D w)=w
    rw [←FD,F.symm_apply_apply]
  have normB:‖B‖≤A:=ContinuousLinearMap.opNorm_le_bound _ A0 (fun v=>by
    have V:=P (B v)
    have E':D (B v)=v:=by change D (F.symm v)=v;rw [←FD,F.apply_symm_apply]
    rw [E'] at V
    exact V)
  exact ⟨B,F.symm.injective,BC,normB⟩

#print axioms actual_staircase_full_inverse_action
#print axioms actual_staircase_construct_residual_preconditioner
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
