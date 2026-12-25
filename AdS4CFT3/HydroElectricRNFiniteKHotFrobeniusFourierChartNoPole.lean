import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusChartPolarPhysical
import AdS4CFT3.HydroElectricRNFiniteKPolarGlobalRobin
/-!
# Actual pole-free driven neighborhood of nonstatic Fourier frequencies
For any physical K>0 and either real root, choose a Fourier
axis point s₀ satisfying |s₀|<κ/4 (the proved Frobenius disk).
The actual chart horizon value b+s₀ is nonzero because real b
is nonzero and Re(s₀)=0. The causal Robin no-mode theorem
then excludes an actual source zero at s₀, producing a true
two-sided complex frequency neighborhood free of polar poles.
-/
noncomputable section
set_option maxHeartbeats 165000
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar HotDarboux

lemma chart_polar_causal_source_nonzero {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    (Rt:rootEq a K c) (A:CrossingChart a ha.le hot) {s:ℂ}
    (P:(K,c,s)∈A.domain) (S:s∈closedRight) (N:(b K c:ℂ)+s≠0):
    chartPolarSource A K c s≠0:=by
  obtain ⟨R,H,_,V⟩:=actual_chart_polar_partner ha hot K0 Rt A P
  intro Z
  have E:robin K c s (chartPolarY A K c s) (chartPolarD A K c s)=0:=V.trans Z
  have B:=closed_causal_no_robin_mode ha.le hot K0 Rt S R E
  have Q:Tendsto (chartPolarY A K c s) (𝓝[<](1:ℝ)) (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with u U
    exact (B u U).symm
  have H0:=tendsto_nhds_unique (end_right R.fieldC) Q
  exact N (H.symm.trans H0)

lemma physical_b_add_axis_ne {a K c:ℝ} (ha:0<a) (K0:0<K) (Rt:rootEq a K c) {s:ℂ}
    (S:s.re=0):(b K c:ℂ)+s≠0:=by
  have N:b K c≠0:=by
    unfold b
    exact div_ne_zero (pow_ne_zero _ K0.ne') (mul_ne_zero two_ne_zero (root_nonzero ha K0 Rt))
  intro Z
  have E:=congrArg Complex.re Z
  simp only [add_re,ofReal_re,S,add_zero,zero_re] at E
  exact N E

theorem actual_chart_Fourier_polefree_disk {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    (Rt:rootEq a K c) {s₀:ℂ} (S:s₀∈frobOpenDisk a) (Axis:s₀.re=0):
    let A:=frequencyChart a K c ha.le hot s₀
    ∃δ:ℝ,0<δ∧∀s∈ball s₀ δ,(K,c,s)∈A.domain∧chartPolarSource A K c s≠0∧
      AnalyticAt ℂ (chartPolarResponse A K c) s:=by
  let A:=frequencyChart a K c ha.le hot s₀
  have P:(K,c,s₀)∈A.domain:=frequency_chart_center_mem_domain ha.le hot S
  have P0:{s|(K,c,s)∈A.domain}∈𝓝 s₀:=frequency_chart_fixed_neighborhood ha.le hot S
  have N:=chart_polar_causal_source_nonzero ha hot K0 Rt A P (show s₀∈closedRight from Axis.ge)
    (physical_b_add_axis_ne ha K0 Rt Axis)
  have C:ContinuousAt (chartPolarSource A K c) s₀:=(chart_polar_analytic_coefficients A P).1.continuousAt
  have U:=C.tendsto.eventually_ne N
  have H:∀ᶠ s in 𝓝 s₀,(K,c,s)∈A.domain∧chartPolarSource A K c s≠0:=by
    filter_upwards [P0,U] with s P N;exact ⟨P,N⟩
  obtain ⟨δ,D,E⟩:=Metric.mem_nhds_iff.mp H
  refine ⟨δ,D,fun s S=>?_⟩
  obtain ⟨Q,R⟩:=E S
  obtain ⟨A0,B0⟩:=chart_polar_analytic_coefficients A Q
  exact ⟨Q,R,B0.neg.div A0 R⟩

theorem actual_chart_causal_response {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    (Rt:rootEq a K c) (A:CrossingChart a ha.le hot) {s:ℂ}
    (P:(K,c,s)∈A.domain) (S:s∈closedRight) (N:chartPolarSource A K c s≠0):
    chartPolarResponse A K c s=Polar.response ha.le hot K0 Rt S:=by
  obtain ⟨R,_,V,U⟩:=actual_chart_polar_partner ha hot K0 Rt A P
  have E:=Polar.response_actual ha.le hot K0 Rt S R
  rw [V,U] at E
  unfold chartPolarResponse
  apply (div_eq_iff N).mpr
  rw [mul_comm]
  exact E

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
