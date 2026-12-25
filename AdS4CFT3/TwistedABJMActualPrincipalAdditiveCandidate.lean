import AdS4CFT3.TwistedABJMActualPrincipalAdditiveShellInverse
/-! Fixed-integer actual log Bethe root certificate with the explicit genuine
admittance inverse and exact mixed shell-change variation. There is no
off-shell multiplicative row-growth factor. Global strict-strip label
uniqueness and automatic original physical handle activity apply. -/
noncomputable section
open scoped Classical Topology NNReal Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Metric Set Matrix
variable {N k:ℕ}{η:ℂ}{θ:Fin 4→ℝ}
theorem actual_principal_additive_shell_candidate(hk:0<k)(η:ℂ)(θ:Fin 4→ℝ)
    (n:CoeffIndex N→ℤ)(l:CoeffPoint N)
    {h d B σ ε:ℝ}(h0:0≤h)(h16:h≤1/16)(d0:0<d)(d38:d≤3/8)(B0:0≤B)(σ0:0<σ)(ε0:0≤ε)
    (P:actualCompactRadialClearance (actualPhysicalAngleFugacity θ) l (d+8*h))
    (W:actualLogWeylCenterMargin l h)
    (Count:actualRadialRowShellPopulationBound l B)
    (H:∀w∈closedBall l h,actualPrincipalCartanStrip θ w)
    (Sig:∀i j,actualFourSinOrientedMargin (actualPhysicalAngleFugacity θ) (actualLogChartRatio l (.inl i) (.inr j)) σ)
    (E:‖actualPrincipalAdditiveResidual k η θ n l‖≤ε)
    {c:ℝ≥0}(c1:c<1)
    (Q:actualPrincipalAdditiveInverseConstant N k B σ*(2*actualShellChangeSumBudget B h d)≤(c:ℝ))
    (D:actualPrincipalAdditiveInverseConstant N k B σ*ε≤(1-(c:ℝ))*h):
    ∃y∈closedBall l h,ActiveOriginalVacuum k (Complex.exp η) (actualPhysicalAngleFugacity θ) (actualExpCartanLogPoint y)∧
      actualPrincipalIntegerLabel k η θ y n∧
      ‖y-l‖≤actualPrincipalAdditiveInverseConstant N k B σ*ε/(1-(c:ℝ))∧
      ∀z,actualPrincipalCartanStrip θ z→actualPrincipalIntegerLabel k η θ z n→z=y:=by
  let F:=actualPrincipalAdditiveResidual k η θ n
  let A:=actualPrincipalAdditiveInverseConstant N k B σ
  let K:=2*actualShellChangeSumBudget B h d
  have den:0<1-Real.exp (-1):=sub_pos.mpr (by rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (by norm_num))
  have K0:0≤K:=by unfold K actualShellChangeSumBudget;positivity
  have Hl:=H l (mem_closedBall_self h0)
  obtain ⟨X,XI,XC,XN⟩:=actual_principal_additive_preconditioner hk η θ n l Hl B0 σ0 Sig Count
  have A0:0≤A:=(norm_nonneg X).trans XN
  have Err:‖X (F l)‖≤A*ε:=(X.le_opNorm _).trans (mul_le_mul XN E (norm_nonneg _) A0)
  have Q'(w:CoeffPoint N)(hw:w∈closedBall l h):
      ‖ContinuousLinearMap.id ℂ (CoeffPoint N)-X.comp (fderiv ℂ F w)‖₊≤c:=by
    have V:‖fderiv ℂ F w-fderiv ℂ F l‖≤K:=
      actual_principal_additive_shell_variation k η θ n l w h0 h16 d0 d38 B0 P Count Hl (H w hw) hw
    have E':‖ContinuousLinearMap.id ℂ (CoeffPoint N)-X.comp (fderiv ℂ F w)‖≤
        ‖ContinuousLinearMap.id ℂ (CoeffPoint N)-X.comp (fderiv ℂ F l)‖+‖X‖*K:=
      preconditioned_derivative_change_from_center X _ _ V
    rw [show X.comp (fderiv ℂ F l)=ContinuousLinearMap.id ℂ _ from XC,sub_self,norm_zero,zero_add] at E'
    exact_mod_cast E'.trans ((mul_le_mul_of_nonneg_right XN K0).trans Q)
  obtain ⟨y,hy,Fy,dist,uniq⟩:=preconditioned_closed_ball_derivative_certificate F X XI l h0 c1
    (Err.trans D) (fderiv ℂ F) (fun z hz=>(actual_principal_additive_differentiable k η θ n z (H z hz)).hasFDerivAt) Q'
  have Ly:actualPrincipalIntegerLabel k η θ y n:=(actual_principal_additive_residual_zero_iff k η θ n y).mp Fy
  have S:= (actual_principal_vacuum_iff_labels k η θ y (H y hy)).mpr ⟨n,Ly⟩
  have Xy:actualLogChartDistinct y:=actual_log_weyl_margin_distinct_ball l (by linarith) W y hy
  have V:=actual_principal_strict_vacuum_active hk η θ y (H y hy) Xy S
  have cp:0<1-(c:ℝ):=sub_pos.mpr (by exact_mod_cast c1)
  exact ⟨y,hy,V,Ly,dist.trans (div_le_div_of_nonneg_right Err cp.le),
    fun z Z Lz=>actual_principal_fixed_integer_unique hk η θ Z (H y hy) Lz Ly⟩

#print axioms actual_principal_additive_shell_candidate
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
