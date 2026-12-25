import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusFixedKPhysicalChart
/-!
# Genuine low-frequency polar pole-free neighborhood at fixed K>0
The true fixed-K Darboux partner at s=0 has nonzero
horizon value b. A zero actual Robin source would give a
nonzero closed-causal normalizable field, contradicting
the previously proved exact causal Robin no-mode theorem.
Analytic source continuity then gives an actual two-sided
complex frequency neighborhood with no polar poles.
-/
noncomputable section
set_option maxHeartbeats 155000
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar HotDarboux

theorem fixed_polar_static_source_ne {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    (Rt:rootEq a K c):fixedPolarSource a K c ha.le hot 0≠0:=by
  have M:fixedKDomain a K c ha.le hot∈𝓝 (0:ℂ):=fixed_K_domain_mem_nhds ha.le hot
  have P:(0:ℂ)∈fixedKDomain a K c ha.le hot:=mem_of_mem_nhds M
  obtain ⟨R,H,_,U⟩:=actual_fixed_K_polar_partner ha hot K0 Rt P
  intro Z
  have E:robin K c 0 (fixedPolarY a K c ha.le hot 0) (fixedPolarD a K c ha.le hot 0)=0:=U.trans Z
  have B:=closed_causal_no_robin_mode ha.le hot K0 Rt (s:=(0:ℂ)) (by norm_num) R E
  have Q:Tendsto (fixedPolarY a K c ha.le hot 0) (𝓝[<](1:ℝ)) (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with u Uu
    exact (B u Uu).symm
  have X:=tendsto_nhds_unique (end_right R.fieldC) Q
  have N:(b K c:ℂ)≠0:=ofReal_ne_zero.mpr (by
    unfold b
    exact div_ne_zero (pow_ne_zero _ K0.ne') (mul_ne_zero two_ne_zero (root_nonzero ha K0 Rt)))
  rw [H,add_zero] at X
  exact N X

/-- A genuine complex disk, including negative Re(s), on which
the actual fixed-K physical Green function is holomorphic
and no actual chart Robin source vanishes. -/
theorem actual_fixed_K_polar_no_pole_disk {a K c:ℝ} (ha:0<a) (hot:a<3)
    (K0:0<K) (Rt:rootEq a K c):
    ∃δ:ℝ,0<δ∧∀s∈ball (0:ℂ) δ,
      s∈fixedKDomain a K c ha.le hot∧fixedPolarSource a K c ha.le hot s≠0∧
      AnalyticAt ℂ (fixedPolarResponse a K c ha.le hot) s:=by
  have A:fixedKDomain a K c ha.le hot∈𝓝 (0:ℂ):=fixed_K_domain_mem_nhds ha.le hot
  have P: (0:ℂ)∈fixedKDomain a K c ha.le hot:=mem_of_mem_nhds A
  have C:ContinuousAt (fixedPolarSource a K c ha.le hot) 0:=
    (fixed_polar_analytic_coefficients ha.le hot P).1.continuousAt
  have N:=C.tendsto.eventually_ne (fixed_polar_static_source_ne ha hot K0 Rt)
  have T:∀ᶠ s in 𝓝 (0:ℂ),s∈fixedKDomain a K c ha.le hot∧fixedPolarSource a K c ha.le hot s≠0:=by
    filter_upwards [A,N] with s P N
    exact ⟨P,N⟩
  obtain ⟨δ,δ0,D⟩:=Metric.mem_nhds_iff.mp T
  refine ⟨δ,δ0,fun s S=>?_⟩
  obtain ⟨P0,N0⟩:=D S
  obtain ⟨U,V⟩:=fixed_polar_analytic_coefficients ha.le hot P0
  exact ⟨P0,N0,V.neg.div U N0⟩

theorem actual_fixed_K_physical_response {a K c:ℝ} (ha:0<a) (hot:a<3)
    (K0:0<K) (Rt:rootEq a K c) {s:ℂ} (S:s∈closedRight)
    (P:s∈fixedKDomain a K c ha.le hot) (N:fixedPolarSource a K c ha.le hot s≠0):
    fixedPolarResponse a K c ha.le hot s=Polar.response ha.le hot K0 Rt S:=by
  obtain ⟨R,_,V,U⟩:=actual_fixed_K_polar_partner ha hot K0 Rt P
  have E:=Polar.response_actual ha.le hot K0 Rt S R
  rw [V,U] at E
  unfold fixedPolarResponse
  apply (div_eq_iff N).mpr
  rw [mul_comm]
  exact E

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
