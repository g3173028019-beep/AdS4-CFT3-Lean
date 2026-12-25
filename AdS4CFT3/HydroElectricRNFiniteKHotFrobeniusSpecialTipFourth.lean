import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusSpecialTipDerivative
/-! True canonical fourth jets at the analytic special tip. -/
noncomputable section
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 100000
open Real Complex Set Metric Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar HotDarboux

theorem actual_special_normalized_tip_extension {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    (Rt:rootEq a K c) (S:-(b K c:ℂ)∈incomingOpenHalfStrip a):
    let s₀:=-(b K c:ℂ)
    let A:=frequencyChart a K c ha.le hot s₀
    AnalyticAt ℝ (specialPolarTipDerivative a K c s₀) 1∧
      EqOn (normalizedGlobalY a K c ha hot K0 Rt s₀) (specialPolarTipDerivative a K c s₀)
        (Icc (1-A.r) 1):=by
  let s₀:=-(b K c:ℂ)
  let A:=frequencyChart a K c ha.le hot s₀
  have P:s₀∈A.incomingDomain K c:=incoming_frequency_chart_center ha.le hot S
  have N:A.incomingDomain K c∈𝓝 s₀:=incoming_frequency_neighborhood ha.le hot S
  have Ya:AnalyticAt ℂ (A.banachPolarY (ha:=ha) K0 Rt) s₀:=
    (A.banach_polar_analytic (ha:=ha) K0 Rt P).1
  refine ⟨special_polar_tip_derivative_analytic ha hot K0 Rt S,?_⟩
  intro u U
  have U0:u∈Icc (0:ℝ) 1:=⟨by linarith [U.1,A.rlt],U.2⟩
  let L:=ContinuousMap.evalCLM ℂ (M:=ℂ) (⟨u,U0⟩:Icc (0:ℝ) 1)
  have E:normalizedGlobalY a K c ha hot K0 Rt s₀ u=
      deriv (fun z=>A.banachPolarY (ha:=ha) K0 Rt z ⟨u,U0⟩) s₀:=by
    unfold normalizedGlobalY
    rw [if_pos rfl,full_path_at _ U0]
    unfold specialNormalizedY
    rw [dslope_same]
    exact ((L.hasFDerivAt.comp_hasDerivAt s₀ Ya.differentiableAt.hasDerivAt).deriv).symm
  have V:(fun z=>A.banachPolarY (ha:=ha) K0 Rt z ⟨u,U0⟩)=ᶠ[𝓝 s₀]
      (fun z=>polarLocalTip a K c z u):=by
    filter_upwards [N] with z Z
    have H:=actual_incoming_polar_tip_extension A (p:=(K,c,z)) Z ha K0 Rt
    exact ((A.banach_polar_values (ha:=ha) K0 Rt Z ⟨u,U0⟩).1.trans (H.2 U))
  have X:‖((1-u:ℝ):ℂ)‖≤frobRadius a K c:=by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [U.2])]
    exact (show 1-u≤A.r by linarith [U.1]).trans P.1.le
  rw [E,V.deriv_eq,special_tip_parameter_derivative_value hot S X]

theorem normalized_global_fourth {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) (Rt:rootEq a K c)
    {s:ℂ} (S:s∈incomingOpenHalfStrip a):
    let Y:=normalizedGlobalY a K c ha hot K0 Rt s
    let D:=normalizedGlobalD a K c ha hot K0 Rt s
    RegularFourth a K c s Y D (filledAccel a K c s Y D) (masterThird a K c s Y D)
      (masterFourth a K c s Y D):=by
  by_cases E:s= -(b K c:ℂ)
  · subst s
    let A:=frequencyChart a K c ha.le hot (-(b K c:ℂ))
    obtain ⟨C,H⟩:=actual_special_normalized_tip_extension ha hot K0 Rt S
    have B:Regular a K c (-(b K c:ℂ)) (normalizedGlobalY a K c ha hot K0 Rt (-(b K c:ℂ)))
        (normalizedGlobalD a K c ha hot K0 Rt (-(b K c:ℂ))):=
      (actual_normalized_global_polar ha hot K0 Rt S).1
    exact actual_incoming_polar_fourth_from_analytic_tip ha.le hot K0 Rt (incoming_open_mem S)
      B A.rpos A.rlt C H
  · let A:=frequencyChart a K c ha.le hot s
    have P:s∈A.incomingDomain K c:=incoming_frequency_chart_center ha.le hot S
    unfold normalizedGlobalY normalizedGlobalD
    simp only [if_neg E]
    simpa only [chartPolarY,chartPolarD,A,incomingGlobalY,incomingGlobalD] using
      actual_incoming_polar_scaled_fourth ha hot K0 Rt A P (s+(b K c:ℂ))⁻¹

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
