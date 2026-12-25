import AdS4CFT3.ThermalHairHomogeneousNodelessStaticComparison
import AdS4CFT3.ThermalHairHomogeneousStaticBFCountertermLimits
import AdS4CFT3.ThermalHairHomogeneousActualDirichletFreeStability

/-! # Nodeless true selected static fluctuation implies Dirichlet freedom

Use the true zero-frequency physical J=0 selected master as
a ground-state reference. Its strict positivity throughout the
exterior forces the real growing master and its actual static
cross Wronskian positive. At a Dirichlet growing root, the BF
limit of that Wronskian is −α₀ β_n, nonpositive because the
two profiles are positive and their true BF terminal coefficients
have the proper sign. This contradicts the positive Wronskian.
No global positivity of the original potential is required.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem positive_actual_BF_master_source_nonneg
    {R μ:ℝ} (mp:0<μ) {s:ℝ→ℝ} {ψ η:ℝ→ℂ} {α β:ℂ}
    (H:HomogeneousBFTrace μ s ψ η α β) (pos:∀r>R,0<(ψ r).re):
    0≤α.re:=by
  have L:=Complex.continuous_re.continuousAt.tendsto.comp (static_BF_value_over_log_limit mp H)
  apply ge_of_tendsto L
  filter_upwards [eventually_gt_atTop R,eventually_gt_atTop (0:ℝ),
    (static_BF_log_real_diverges mp).eventually (eventually_gt_atTop 0)] with r hr rp lp
  change 0≤(homogeneousBFValue ψ r/dynBFLog μ r).re
  rw [div_eq_mul_inv]
  simp only [dynBFLog,←Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    homogeneousBFValue,zero_mul]
  exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pos r hr).le) (inv_nonneg.mpr lp.le)

theorem positive_actual_dirichlet_BF_response_nonneg
    {R μ:ℝ} {s:ℝ→ℝ} {ψ η:ℝ→ℂ} {β:ℂ}
    (H:HomogeneousBFTrace μ s ψ η 0 β) (pos:∀r>R,0<(ψ r).re):
    0≤β.re:=by
  have L:=Complex.continuous_re.continuousAt.tendsto.comp H.response
  apply ge_of_tendsto L
  filter_upwards [eventually_gt_atTop R] with r hr
  change 0≤(homogeneousBFValue ψ r-dynBFLog μ r*0).re
  simp only [mul_zero,sub_zero,homogeneousBFValue,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_nonneg (Real.sqrt_nonneg _) (pos r hr).le

theorem actual_advanced_positive_real_master_near_tip
    {R n:ℝ} (Rp:0<R) {s τ:ℝ→ℝ} {ψ η b c:ℝ→ℂ} {cH:ℂ}
    (H:HomogeneousAdvancedTrace R s τ (n:ℂ) ψ η b c R cH):
    ∀ᶠ r in 𝓝[>]R,0<(ψ r).re:=by
  have B:=Complex.continuous_re.continuousAt.tendsto.comp H.size
  filter_upwards [B.eventually (Ioi_mem_nhds (show (0:ℝ)<((R:ℂ)).re from Rp)),H.field] with r br h
  change 0<(b r).re at br
  rw [h,←Complex.ofReal_mul,←Complex.ofReal_exp]
  simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using
    mul_pos (Real.exp_pos (n*τ r)) br

theorem ActualHomogeneousJostData.actual_nodeless_static_cross_BF_positive
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    (staticpos:∀r>P.R,0<(J.ψ 0 r).re) {n:ℝ} (np:0<n):
    (∀r>P.R,0<(J.ψ (n:ℂ) r).re)∧
      0<(J.β 0).re*(J.α (n:ℂ)).re-(J.α 0).re*(J.β (n:ℂ)).re:=by
  have z0:(0:ℂ)∈closedLaplace:=by change 0≤(0:ℂ).re;norm_num
  have zn:(n:ℂ)∈closedLaplace:=np.le
  have S:=J.real_rows B T z0
  have H:=J.real_rows B T zn
  obtain ⟨st,_⟩:=StaticFrequency.actual_horizon_real_speed_redshift_limits T B.geom
  have clock(r:ℝ)(hr:P.R<r):HasDerivAt τ (1/P.s r) r:=by
    simpa only [one_div] using J.background.clock r hr
  have opt:=true_nonextremal_optical_clock_atBot T.gravity T.speed T.speedRatio clock
  have tip:=actual_advanced_positive_real_master_near_tip T.radius (J.physical_rows B T zn).2
  have Wtip:=actual_static_cross_Wronskian_tip_zero np (J.physical_rows B T z0).2
    (J.physical_rows B T zn).2 st opt
  obtain ⟨positive,mono⟩:=actual_static_nodeless_master_positive_pair np S H T.speed staticpos tip Wtip
  have UV:=actual_static_cross_Wronskian_BF_limit B T (J.physical_BF B T z0) (J.physical_BF B T zn)
  let a:=P.R+1
  have ra:P.R<a:=lt_add_one _
  have lower:realStaticCrossWronskian (J.ψ 0) (J.η 0) (J.ψ (n:ℂ)) (J.η (n:ℂ)) a≤
      (J.β 0).re*(J.α (n:ℂ)).re-(J.α 0).re*(J.β (n:ℂ)).re:=by
    apply ge_of_tendsto UV
    filter_upwards [eventually_gt_atTop a] with r hr
    exact (mono ra (ra.trans hr) hr).le
  exact ⟨fun r hr=>(positive r hr).1,((positive a ra).2).trans_le lower⟩

theorem ActualHomogeneousJostData.actual_nodeless_static_Dirichlet_free
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    (staticpos:∀r>P.R,0<(J.ψ 0 r).re):
    ∀n:ℝ,0<n→J.α (n:ℂ)≠0:=by
  intro n np e
  have z0:(0:ℂ)∈closedLaplace:=by change 0≤(0:ℂ).re;norm_num
  have zn:(n:ℂ)∈closedLaplace:=np.le
  have a0:=positive_actual_BF_master_source_nonneg B.mupos (J.physical_BF B T z0) staticpos
  obtain ⟨pn,W⟩:=J.actual_nodeless_static_cross_BF_positive B T staticpos np
  have BF:=J.physical_BF B T zn
  rw [e] at BF W
  have bn:=positive_actual_dirichlet_BF_response_nonneg BF pn
  simp only [Complex.zero_re,mul_zero,zero_sub] at W
  exact (neg_nonpos.mpr (mul_nonneg a0 bn)).not_gt W

#print axioms ActualHomogeneousJostData.actual_nodeless_static_Dirichlet_free
end AdS4CFT3.Scalar.Thermal.Homogeneous
