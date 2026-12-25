import AdS4CFT3.TwistedABJMActualPrincipalAdditiveCLM
/-! # Genuine additive derivative variation using the direct CLM proof
The physical integer residual derivative is exactly J off shell.
This replaces the earlier timed-out line-derivative proof by the
direct coordinate continuous-linear construction in the imported
module, and applies the existing exact original mixed edge bound. -/
noncomputable section
open scoped Classical Topology NNReal
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N:ℕ}
theorem actual_principal_additive_fderiv_variation(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)(n:CoeffIndex N→ℤ)
    (l l':CoeffPoint N)(H:actualPrincipalCartanStrip θ l)(H':actualPrincipalCartanStrip θ l')
    (e:Fin N→Fin N→ℝ)
    (E:∀i j,‖actualLogSlopeAt (actualPhysicalAngleFugacity θ) (actualExpCartanLogPoint l) i j-
      actualLogSlopeAt (actualPhysicalAngleFugacity θ) (actualExpCartanLogPoint l') i j‖≤e i j)
    {K:ℝ}(K0:0≤K)(B:∀u,2*actualEdgeBudgetRowSum e u≤K):
    ‖fderiv ℂ (actualPrincipalAdditiveResidual k η θ n) l-
      fderiv ℂ (actualPrincipalAdditiveResidual k η θ n) l'‖≤K:=by
  apply ContinuousLinearMap.opNorm_le_bound _ K0
  intro w
  change ‖fderiv ℂ (actualPrincipalAdditiveResidual k η θ n) l w-fderiv ℂ (actualPrincipalAdditiveResidual k η θ n) l' w‖≤K*‖w‖
  rw [actual_principal_additive_fderiv_action k η θ n l w H,
    actual_principal_additive_fderiv_action k η θ n l' w H']
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro u
  have A:=actual_original_log_action_nonuniform_difference_bound (k:=k) (Y:=actualPhysicalAngleFugacity θ)
    (actualExpCartanLogPoint l) (actualExpCartanLogPoint l') w e E u
  exact A.trans (mul_le_mul_of_nonneg_right (B u) (norm_nonneg _))

#print axioms actual_principal_additive_fderiv_action
#print axioms actual_principal_additive_fderiv_variation
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
