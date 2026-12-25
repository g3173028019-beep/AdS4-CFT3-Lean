import AdS4CFT3.TwistedABJMActualFourChiralAdmittance
import AdS4CFT3.TwistedABJMActualAdmittanceEuclideanInverse
import AdS4CFT3.TwistedABJMActualPairedMeshCandidate
/-! # Physical scalar candidate certificate without graph or mean margins

Combine true oriented chiral admittance with finite radial-shell
population and Euclidean signed energy. The off-shell residual
derivative is diag(actual row multipliers) J, and ε<1 bounds the
inverse row multiplier by 1/(1−ε). Thus the true preconditioner
exists with explicit norm
 sqrt(2N)*(2/k+4M/k²)/(1−ε), M=(4/σ)*B/(1−e⁻¹).
No diagonal/adjacent link lower bound, graph ordering, mean
response or independently assumed inverse is present. The same
actual mixed radial derivative variation provides the scalar
contractivity criterion. Actual paired profile version below has
no upper adjacent-spacing bound; it only needs a strict common
angle chamber and radial separation for the Weyl and shell budget.
-/
noncomputable section
open scoped Classical Topology NNReal
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Metric Set
variable {m N k:ℕ}{τ:ℂ}{Y:Flavors}

theorem actual_chiral_admittance_shell_euclidean_inverse(hk:0<k)(Y:Flavors)(l w:CoeffPoint N)
    (U:∀a,‖Y a‖=1)(Reg:actualLogChartRegular Y l){B σ:ℝ}(B0:0≤B)(σ0:0<σ)
    (H:∀i j,actualFourSinOrientedMargin Y (actualLogChartRatio l (.inl i) (.inr j)) σ)
    (C:actualRadialRowShellPopulationBound l B):
    ‖w‖≤Real.sqrt (2*(N:ℝ))*(2/(k:ℝ)+4*actualShellAdmittanceSumBudget B σ/(k:ℝ)^2)*
      ‖actualLogJacobianAction k Y (actualExpCartanLogPoint l) w‖:=by
  have den:0<1-Real.exp (-1):=sub_pos.mpr (by rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (by norm_num))
  exact actual_admittance_euclidean_sup_inverse hk Y (actualExpCartanLogPoint l) w
    (actualLogChiralAdmittanceBudget l σ) (actual_log_chiral_admittance_edges Y l U Reg σ0 H)
    (by unfold actualShellAdmittanceSumBudget;positivity) (actual_chiral_admittance_shell_row_bound l B0 σ0 C)

def actualChiralAdmittanceResidualConstant(N k:ℕ)(B σ ε:ℝ):ℝ:=
  Real.sqrt (2*(N:ℝ))*(2/(k:ℝ)+4*actualShellAdmittanceSumBudget B σ/(k:ℝ)^2)/(1-ε)

theorem actual_chiral_admittance_residual_constant_nonneg(N k:ℕ){B σ ε:ℝ}
    (B0:0≤B)(σ0:0<σ)(ε1:ε<1):0≤actualChiralAdmittanceResidualConstant N k B σ ε:=by
  have den:0<1-Real.exp (-1):=sub_pos.mpr (by rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (by norm_num))
  unfold actualChiralAdmittanceResidualConstant actualShellAdmittanceSumBudget
  positivity

theorem actual_admittance_residual_action_bound(hk:0<k)(U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)
    (l w:CoeffPoint (m+1))(Reg:actualLogChartRegular Y l)
    {B σ ε:ℝ}(B0:0≤B)(σ0:0<σ)(ε1:ε<1)
    (H:∀i j,actualFourSinOrientedMargin Y (actualLogChartRatio l (.inl i) (.inr j)) σ)
    (C:actualRadialRowShellPopulationBound l B)
    (E:‖actualLogMultiplicativeResidual k τ Y l‖≤ε):
    ‖w‖≤actualChiralAdmittanceResidualConstant (m+1) k B σ ε*
      ‖fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l w‖:=by
  let A:=Real.sqrt (2*((m+1:ℕ):ℝ))*(2/(k:ℝ)+4*actualShellAdmittanceSumBudget B σ/(k:ℝ)^2)
  have den:0<1-Real.exp (-1):=sub_pos.mpr (by rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (by norm_num))
  have A0:0≤A:=by unfold A actualShellAdmittanceSumBudget;positivity
  calc
    _≤A*‖actualLogJacobianAction k Y (actualExpCartanLogPoint l) w‖:=
      actual_chiral_admittance_shell_euclidean_inverse hk Y l w U Reg B0 σ0 H C
    _≤A*(‖fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l w‖/(1-ε)):=
      mul_le_mul_of_nonneg_left (actual_offshell_log_action_bound_by_residual ny l w Reg ε1 E) A0
    _=_:=by unfold actualChiralAdmittanceResidualConstant;dsimp [A];ring

theorem actual_finite_residual_preconditioner_from_action_bound
    (D:CoeffPoint N→L[ℂ]CoeffPoint N){A:ℝ}(A0:0≤A)
    (P:∀w,‖w‖≤A*‖D w‖):
    ∃B:CoeffPoint N→L[ℂ]CoeffPoint N,
      Function.Injective B∧B.comp D=ContinuousLinearMap.id ℂ _∧‖B‖≤A:=by
  have inj:Function.Injective D:=by
    intro x y T
    have V:=P (x-y)
    rw [map_sub,T,sub_self,norm_zero,mul_zero] at V
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm V (norm_nonneg _)))
  have bij:Function.Bijective D.toLinearMap:=⟨inj,LinearMap.surjective_of_injective inj⟩
  let F:CoeffPoint N≃L[ℂ]CoeffPoint N:=(LinearEquiv.ofBijective D.toLinearMap bij).toContinuousLinearEquiv
  let B:=F.symm.toContinuousLinearMap
  have FD(w:CoeffPoint N):F w=D w:=rfl
  have BC:B.comp D=ContinuousLinearMap.id ℂ _:=by
    apply ContinuousLinearMap.ext
    intro w
    change F.symm (D w)=w
    rw [←FD,F.symm_apply_apply]
  have normB:‖B‖≤A:=ContinuousLinearMap.opNorm_le_bound _ A0 (fun v=>by
    have V:=P (B v)
    have E:D (B v)=v:=by change D (F.symm v)=v;rw [←FD,F.apply_symm_apply]
    rw [E] at V
    exact V)
  exact ⟨B,F.symm.injective,BC,normB⟩

theorem actual_chiral_admittance_preconditioner(hk:0<k)(U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)
    (l:CoeffPoint (m+1))(Reg:actualLogChartRegular Y l)
    {B σ ε:ℝ}(B0:0≤B)(σ0:0<σ)(ε1:ε<1)
    (H:∀i j,actualFourSinOrientedMargin Y (actualLogChartRatio l (.inl i) (.inr j)) σ)
    (C:actualRadialRowShellPopulationBound l B)
    (E:‖actualLogMultiplicativeResidual k τ Y l‖≤ε):
    ∃X:CoeffPoint (m+1)→L[ℂ]CoeffPoint (m+1),
      Function.Injective X∧X.comp (fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l)=ContinuousLinearMap.id ℂ _∧
      ‖X‖≤actualChiralAdmittanceResidualConstant (m+1) k B σ ε:=
  actual_finite_residual_preconditioner_from_action_bound _
    (actual_chiral_admittance_residual_constant_nonneg _ _ B0 σ0 ε1)
    (fun w=>actual_admittance_residual_action_bound hk U ny l w Reg B0 σ0 ε1 H C E)

theorem actual_chiral_admittance_shell_candidate(hk:0<k)(U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)
    (l:CoeffPoint (m+1)){h d σ ε B:ℝ}
    (h0:0≤h)(h16:h≤1/16)(d0:0<d)(d38:d≤3/8)(σ0:0<σ)(ε0:0≤ε)(ε1:ε<1)(B0:0≤B)
    (P:actualCompactRadialClearance Y l (d+8*h))(W:actualLogWeylCenterMargin l h)
    (Count:actualRadialRowShellPopulationBound l B)
    (H:∀i j,actualFourSinOrientedMargin Y (actualLogChartRatio l (.inl i) (.inr j)) σ)
    (E:‖actualLogMultiplicativeResidual k τ Y l‖≤ε)
    (G:h*((k:ℝ)+2*actualShellSlopeSumBudget B d)≤1)
    {c:ℝ≥0}(c1:c<1)
    (Q:actualChiralAdmittanceResidualConstant (m+1) k B σ ε*
      (2*(1+ε)*h*((k:ℝ)+2*actualShellSlopeSumBudget B d)^2+
        2*(1+ε)*actualShellChangeSumBudget B h d)≤(c:ℝ))
    (R:actualChiralAdmittanceResidualConstant (m+1) k B σ ε*ε≤(1-(c:ℝ))*h):
    ∃y∈closedBall l h,ActiveOriginalVacuum k τ Y (actualExpCartanLogPoint y)∧
      ‖y-l‖≤actualChiralAdmittanceResidualConstant (m+1) k B σ ε*ε/(1-(c:ℝ))∧
      ∀z∈closedBall l h,solutions k τ Y (lowerTuple (actualExpCartanLogPoint z))
        (upperTuple (actualExpCartanLogPoint z))→z=y:=by
  let K:=2*(1+ε)*h*((k:ℝ)+2*actualShellSlopeSumBudget B d)^2+2*(1+ε)*actualShellChangeSumBudget B h d
  let A:=actualChiralAdmittanceResidualConstant (m+1) k B σ ε
  have den:0<1-Real.exp (-1):=sub_pos.mpr (by rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (by norm_num))
  have K0:0≤K:=by unfold K actualShellChangeSumBudget;positivity
  have Reg:=actual_mixed_radial_ball_regular U ny l h0 h16 d0 d38 P l (mem_closedBall_self h0)
  have Rows(u:CoeffIndex (m+1)):‖trueRows k τ Y (actualExpCartanLogPoint l) u‖≤1+ε:=by
    let a:=trueRows k τ Y (actualExpCartanLogPoint l) u
    have N:‖a-1‖≤ε:=(norm_le_pi_norm (actualLogMultiplicativeResidual k τ Y l) u).trans E
    change ‖a‖≤_
    calc
      _=‖(a-1)+1‖:=by congr 1;ring
      _≤‖a-1‖+‖(1:ℂ)‖:=norm_add_le _ _
      _≤_:=by rw [norm_one];linarith
  have CB(u:CoeffIndex (m+1)):actualMixedDerivativeRowBudget k τ Y l h d u≤K:=
    actual_shell_derivative_row_budget l B0 h0 d0 d38 (by positivity) Count G Rows u
  obtain ⟨X,XI,XC,XN⟩:=actual_chiral_admittance_preconditioner hk U ny l Reg B0 σ0 ε1 H Count E
  have A0:0≤A:=(norm_nonneg X).trans XN
  have D:‖X (actualLogMultiplicativeResidual k τ Y l)‖≤A*ε:=
    (X.le_opNorm _).trans (mul_le_mul XN E (norm_nonneg _) A0)
  have Q':‖ContinuousLinearMap.id ℂ (CoeffPoint (m+1))-X.comp
      (fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l)‖+‖X‖*K≤(c:ℝ):=by
    rw [XC,sub_self,norm_zero,zero_add]
    exact (mul_le_mul_of_nonneg_right XN K0).trans Q
  obtain ⟨y,hy,V,F,N⟩:=actual_mixed_candidate_active_root_certificate U ny l h0 h16 d0 d38 K0 P W CB
    X XI c1 (D.trans R) Q'
  have cpos:0<1-(c:ℝ):=sub_pos.mpr (by exact_mod_cast c1)
  exact ⟨y,hy,V,F.trans (div_le_div_of_nonneg_right D cpos.le),N⟩

theorem actual_paired_profile_full_sine_margin(x δ:Fin (m+1)→ℝ)(θ:Fin 4→ℝ)
    {lo hi σ:ℝ}(σ0:0<σ)(D:∀i,lo≤δ i∧δ i≤hi)
    (H:actualUniformPairedAngleChamber θ lo hi σ)(i j:Fin (m+1)):
    actualFourSinOrientedMargin (actualPhysicalAngleFugacity θ)
      (actualLogChartRatio (actualPairedTrialLog x δ) (.inl i) (.inr j)) σ:=by
  rw [actual_log_chart_ratio_eq]
  refine ⟨(actual_paired_oriented_regular x δ θ σ0 D (actual_uniform_chamber_strict θ σ0 H) i j).2.1,?_⟩
  intro a
  rw [actual_paired_trial_ratio_norm,actual_paired_trial_letter_im,abs_mul,abs_of_pos (Real.exp_pos _),mul_comm σ]
  exact mul_le_mul_of_nonneg_left (actual_uniform_letter_sine_abs θ δ σ0 D H i j a) (Real.exp_pos _).le

theorem actual_paired_mesh_admittance_candidate(hk:0<k)
    (x δ:Fin (m+1)→ℝ)(θ:Fin 4→ℝ)
    {lo hi σ s h d ε:ℝ}(σ0:0<σ)(s0:0<s)(s1:s≤1)
    (h0:0≤h)(h16:h≤1/16)(d0:0<d)(d38:d≤3/8)(ε0:0≤ε)(ε1:ε<1)
    (D:∀i,lo≤δ i∧δ i≤hi)(Ch:actualUniformPairedAngleChamber θ lo hi σ)
    (S:∀i j,i≠j→s≤|x i-x j|)
    (ChClear:d+8*h≤σ/2)(WClear:8*h<s)
    (E:‖actualLogMultiplicativeResidual k τ (actualPhysicalAngleFugacity θ) (actualPairedTrialLog x δ)‖≤ε)
    (G:h*((k:ℝ)+2*actualShellSlopeSumBudget (actualPairedMeshShellCount s) d)≤1)
    {c:ℝ≥0}(c1:c<1)
    (Q:actualChiralAdmittanceResidualConstant (m+1) k (actualPairedMeshShellCount s) σ ε*
       (2*(1+ε)*h*((k:ℝ)+2*actualShellSlopeSumBudget (actualPairedMeshShellCount s) d)^2+
       2*(1+ε)*actualShellChangeSumBudget (actualPairedMeshShellCount s) h d)≤(c:ℝ))
    (R:actualChiralAdmittanceResidualConstant (m+1) k (actualPairedMeshShellCount s) σ ε*ε≤(1-(c:ℝ))*h):
    ∃y∈closedBall (actualPairedTrialLog x δ) h,
      ActiveOriginalVacuum k τ (actualPhysicalAngleFugacity θ) (actualExpCartanLogPoint y)∧
      ‖y-actualPairedTrialLog x δ‖≤actualChiralAdmittanceResidualConstant (m+1) k
        (actualPairedMeshShellCount s) σ ε*ε/(1-(c:ℝ))∧
      ∀z∈closedBall (actualPairedTrialLog x δ) h,
        solutions k τ (actualPhysicalAngleFugacity θ) (lowerTuple (actualExpCartanLogPoint z))
          (upperTuple (actualExpCartanLogPoint z))→z=y:=by
  let l:=actualPairedTrialLog x δ
  let Y:=actualPhysicalAngleFugacity θ
  have U:∀a,‖Y a‖=1:=actual_angle_fugacity_unit θ
  have ny:∀a,Y a≠0:=fun _=>Complex.exp_ne_zero _
  have P:actualCompactRadialClearance Y l (d+8*h):=actual_paired_profile_compact_clearance x δ θ σ0 D Ch ChClear
  obtain ⟨XL,XU⟩:=actual_paired_mesh_radial_spacing x δ S
  have W:actualLogWeylCenterMargin l h:=actual_weyl_center_margin_from_radial_spacing l h0 s0 s1 WClear XL XU
  have Count:actualRadialRowShellPopulationBound l (actualPairedMeshShellCount s):=
    actual_radial_shell_population_from_spacing l s0 XL XU
  exact actual_chiral_admittance_shell_candidate hk U ny l h0 h16 d0 d38 σ0 ε0 ε1
    (by unfold actualPairedMeshShellCount;positivity) P W Count
    (actual_paired_profile_full_sine_margin x δ θ σ0 D Ch) E G c1 Q R

#print axioms actual_chiral_admittance_preconditioner
#print axioms actual_paired_mesh_admittance_candidate
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
