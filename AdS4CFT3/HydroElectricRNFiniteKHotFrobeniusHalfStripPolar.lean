import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusHalfStripChart
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusFourierChartNoPole
/-!
# Every finite Fourier frequency has a true pole-free hot polar chart
The exact Darboux partner and Robin readout are the original ones.
The incoming unit-horizon chart is now available without the
low-frequency disk restriction. The actual Robin no-mode theorem
excludes a source zero at every real oscillatory frequency. Hence
its physical scalar response has an analytic complex crossing
neighborhood about each point of the entire Fourier axis.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar HotDarboux

theorem actual_incoming_polar_partner {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    (Rt:rootEq a K c) (A:CrossingChart a ha.le hot) {s:ℂ} (P:s∈A.incomingDomain K c):
    let Y:=chartPolarY A K c s
    let D:=chartPolarD A K c s
    Regular a K c s Y D∧Y 1=(b K c:ℂ)+s∧Y 0=chartPolarValue A K c s∧
      robin K c s Y D=chartPolarSource A K c s:=by
  dsimp only
  let p:FrobParameter:=(K,c,s)
  let y:=A.Y p
  let d:=A.D p
  obtain ⟨R,H,U,C⟩:=A.incoming_regular P
  have B:Regular a K c s (chartPolarY A K c s) (chartPolarD A K c s):=
    actual_hot_dynamic_partner ha hot K0 Rt R
  have D0:d 0=A.canon p+s*y 0:=by
    have E:canonical s y d=A.canon p:=C
    unfold canonical at E
    exact eq_add_of_sub_eq E
  have L:(b K c:ℂ)*((c/K:ℝ):ℂ)=(K:ℂ)/2:=by
    unfold b
    push_cast
    field_simp [ofReal_ne_zero.mpr K0.ne',ofReal_ne_zero.mpr (root_nonzero ha K0 Rt)]
  have N:=actual_partner_UV ha K0 Rt s y d
  refine ⟨B,?_,?_,?_⟩
  · change partnerY a K c s y d 1=_
    have e:y 1=1:=H
    unfold partnerY W Polar.S
    rw [e]
    simp [f]
  · change partnerY a K c s y d 0=_
    have U':y 0=A.source p:=U
    rw [N.1,D0,U']
    unfold chartPolarValue
    change _=((b K c:ℂ)+(c/K:ℝ))*A.source p-A.canon p
    ring
  · change robin K c s (partnerY a K c s y d) (partnerD a K c s y d)=_
    have U':y 0=A.source p:=U
    rw [N.2,D0,U']
    unfold chartPolarSource
    change _=(b K c:ℂ)*A.canon p-((K:ℂ)/2+s^2)*A.source p
    linear_combination (norm:=ring) -A.source p*L

theorem incoming_polar_analytic_coefficients {a K c:ℝ} {ha:0≤a} {hot:a<3}
    (A:CrossingChart a ha hot) {s:ℂ} (P:s∈A.incomingDomain K c):
    AnalyticAt ℂ (chartPolarSource A K c) s∧AnalyticAt ℂ (chartPolarValue A K c) s:=by
  obtain ⟨U,C⟩:=A.incoming_readouts_analytic P
  exact ⟨(analyticAt_const.mul C).sub ((analyticAt_const.add (analyticAt_id.pow 2)).mul U),
    (analyticAt_const.mul U).sub C⟩

lemma incoming_polar_causal_source_nonzero {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    (Rt:rootEq a K c) (A:CrossingChart a ha.le hot) {s:ℂ}
    (P:s∈A.incomingDomain K c) (S:s∈closedRight) (N:(b K c:ℂ)+s≠0):
    chartPolarSource A K c s≠0:=by
  obtain ⟨R,H,_,V⟩:=actual_incoming_polar_partner ha hot K0 Rt A P
  intro Z
  have E:robin K c s (chartPolarY A K c s) (chartPolarD A K c s)=0:=V.trans Z
  have B:=closed_causal_no_robin_mode ha.le hot K0 Rt S R E
  have Q:Tendsto (chartPolarY A K c s) (𝓝[<](1:ℝ)) (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with u U
    exact (B u U).symm
  have H0:=tendsto_nhds_unique (end_right R.fieldC) Q
  exact N (H.symm.trans H0)

theorem actual_incoming_Fourier_polefree_disk {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    (Rt:rootEq a K c) {s₀:ℂ} (Axis:s₀.re=0):
    let A:=frequencyChart a K c ha.le hot s₀
    ∃δ:ℝ,0<δ∧∀s∈ball s₀ δ,s∈A.incomingDomain K c∧chartPolarSource A K c s≠0∧
      AnalyticAt ℂ (chartPolarResponse A K c) s:=by
  let A:=frequencyChart a K c ha.le hot s₀
  have S:s₀∈incomingOpenHalfStrip a:=by
    change -hotKappa a/4<s₀.re
    rw [Axis]
    have H:=frob_kappa_pos hot
    linarith
  have P:s₀∈A.incomingDomain K c:=incoming_frequency_chart_center ha.le hot S
  have P0:A.incomingDomain K c∈𝓝 s₀:=incoming_frequency_neighborhood ha.le hot S
  have N:=incoming_polar_causal_source_nonzero ha hot K0 Rt A P (show s₀∈closedRight from Axis.ge)
    (physical_b_add_axis_ne ha K0 Rt Axis)
  have C:ContinuousAt (chartPolarSource A K c) s₀:=(incoming_polar_analytic_coefficients A P).1.continuousAt
  have U:=C.tendsto.eventually_ne N
  have H:∀ᶠ s in 𝓝 s₀,s∈A.incomingDomain K c∧chartPolarSource A K c s≠0:=by
    filter_upwards [P0,U] with s P N;exact ⟨P,N⟩
  obtain ⟨δ,D,E⟩:=Metric.mem_nhds_iff.mp H
  refine ⟨δ,D,fun s S=>?_⟩
  obtain ⟨Q,R⟩:=E S
  obtain ⟨A0,B0⟩:=incoming_polar_analytic_coefficients A Q
  exact ⟨Q,R,B0.neg.div A0 R⟩

theorem actual_incoming_causal_response {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    (Rt:rootEq a K c) (A:CrossingChart a ha.le hot) {s:ℂ}
    (P:s∈A.incomingDomain K c) (S:s∈closedRight) (N:chartPolarSource A K c s≠0):
    chartPolarResponse A K c s=Polar.response ha.le hot K0 Rt S:=by
  obtain ⟨R,_,V,U⟩:=actual_incoming_polar_partner ha hot K0 Rt A P
  have E:=Polar.response_actual ha.le hot K0 Rt S R
  rw [V,U] at E
  unfold chartPolarResponse
  apply (div_eq_iff N).mpr
  rw [mul_comm]
  exact E

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
