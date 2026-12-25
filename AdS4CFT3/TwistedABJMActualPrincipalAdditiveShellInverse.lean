import AdS4CFT3.TwistedABJMActualPrincipalAdditiveDerivative
import AdS4CFT3.TwistedABJMActualPrincipalVacuumActivity
/-! The true fixed-integer additive residual inverse is the actual original
log-J inverse, and its genuine derivative variation is bounded by the mixed
shell-change sum alone (no multiplicative row-factor growth). -/
noncomputable section
open scoped Classical Topology NNReal Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Metric Set Matrix
variable {N k:ℕ}{η:ℂ}{θ:Fin 4→ℝ}
def actualPrincipalAdditiveInverseConstant(N k:ℕ)(B σ:ℝ):ℝ:=
  Real.sqrt (2*(N:ℝ))*(2/(k:ℝ)+4*actualShellAdmittanceSumBudget B σ/(k:ℝ)^2)

theorem actual_principal_additive_preconditioner(hk:0<k)(η:ℂ)(θ:Fin 4→ℝ)
    (n:CoeffIndex N→ℤ)(l:CoeffPoint N)(H:actualPrincipalCartanStrip θ l)
    {B σ:ℝ}(B0:0≤B)(σ0:0<σ)
    (Sig:∀i j,actualFourSinOrientedMargin (actualPhysicalAngleFugacity θ) (actualLogChartRatio l (.inl i) (.inr j)) σ)
    (Count:actualRadialRowShellPopulationBound l B):
    ∃X:CoeffPoint N→L[ℂ]CoeffPoint N,
      Function.Injective X∧
      X.comp (fderiv ℂ (actualPrincipalAdditiveResidual k η θ n) l)=ContinuousLinearMap.id ℂ _∧
      ‖X‖≤actualPrincipalAdditiveInverseConstant N k B σ:=by
  have den:0<1-Real.exp (-1):=sub_pos.mpr (by rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (by norm_num))
  have A0:0≤actualPrincipalAdditiveInverseConstant N k B σ:=by
    unfold actualPrincipalAdditiveInverseConstant actualShellAdmittanceSumBudget;positivity
  apply actual_finite_residual_preconditioner_from_action_bound _ A0
  intro w
  rw [actual_principal_additive_fderiv_action k η θ n l w H]
  exact actual_chiral_admittance_shell_euclidean_inverse hk (actualPhysicalAngleFugacity θ) l w
    (actual_angle_fugacity_unit θ) (actual_principal_strip_original_regular θ l H) B0 σ0 Sig Count

theorem actual_principal_additive_shell_variation(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)
    (n:CoeffIndex N→ℤ)(l w:CoeffPoint N)
    {h d B:ℝ}(h0:0≤h)(h16:h≤1/16)(d0:0<d)(d38:d≤3/8)(B0:0≤B)
    (P:actualCompactRadialClearance (actualPhysicalAngleFugacity θ) l (d+8*h))
    (Count:actualRadialRowShellPopulationBound l B)
    (H:actualPrincipalCartanStrip θ l)(Hw:actualPrincipalCartanStrip θ w)(W:w∈closedBall l h):
    ‖fderiv ℂ (actualPrincipalAdditiveResidual k η θ n) w-
      fderiv ℂ (actualPrincipalAdditiveResidual k η θ n) l‖≤2*actualShellChangeSumBudget B h d:=by
  have U:=actual_angle_fugacity_unit θ
  have ny:∀a,actualPhysicalAngleFugacity θ a≠0:=fun _=>Complex.exp_ne_zero _
  have E(i j:Fin N):‖actualLogSlopeAt (actualPhysicalAngleFugacity θ) (actualExpCartanLogPoint w) i j-
      actualLogSlopeAt (actualPhysicalAngleFugacity θ) (actualExpCartanLogPoint l) i j‖≤
        actualMixedRadialSlopeChangeBudget l h d i j:=
    (actual_mixed_radial_ball_edge_budget U ny l h0 h16 d0 d38 P w W i j).2
  have den:0<1-Real.exp (-1):=sub_pos.mpr (by rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (by norm_num))
  have K0:0≤2*actualShellChangeSumBudget B h d:=by unfold actualShellChangeSumBudget;positivity
  exact actual_principal_additive_fderiv_variation k η θ n w l Hw H _ E K0
    (fun u=>mul_le_mul_of_nonneg_left (actual_mixed_row_budgets_from_shell_population l B0 h0 d0 d38 Count u).2 (by norm_num))

#print axioms actual_principal_additive_preconditioner
#print axioms actual_principal_additive_shell_variation
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
