import AdS4CFT3.ThermalHairPolarDynamicRobinCutoff

/-!
# Continuity of the actual cutoff jet and exact endpoint supports

The product tau=r theta′ is continuous over the exterior, so
the finite transition region can be treated by the same compact
potential-coefficient bound as the original finite-hair system.
It vanishes exactly near the horizon and equals −theta² on the
entire UV tail. No spectral estimate across a singular reciprocal
logarithm is needed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter
open scoped Topology

def robinTau (μ κ a r:ℝ):ℝ:=r*deriv (robinTheta μ κ a) r

theorem robinTheta_jet_zero_below {μ κ a r:ℝ} (ra:r<a):
    HasDerivAt (robinTheta μ κ a) 0 r:=by
  apply (hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds ra] with t h
  exact robinTheta_zero_below h.le

theorem robinTau_zero_below {μ κ a r:ℝ} (ra:r<a):
    robinTau μ κ a r=0:=by
  unfold robinTau
  rw [(robinTheta_jet_zero_below (μ:=μ) (κ:=κ) ra).deriv,mul_zero]

theorem robinTau_uv_eq {μ κ a r:ℝ}
    (rp:0<r) (mp:0<μ) (H:∀t≥a,0<robinEll μ κ t) (ra:a+1<r):
    robinTau μ κ a r=-(robinTheta μ κ a r)^2:=by
  unfold robinTau
  rw [(robinTheta_uv_jet (R:=0) rp mp H ra).deriv]
  field_simp [rp.ne']

theorem robinTau_continuous_exterior {R μ κ a:ℝ} (rp:0<R) (mp:0<μ)
    (H:∀r≥a,0<robinEll μ κ r):
    ContinuousOn (robinTau μ κ a) (Ioi R):=by
  have J:ContDiffOn ℝ 1 (robinTheta μ κ a) (Ioi R):=
    fun r hr=>(robinTheta_C1_exterior rp mp H r hr).contDiffWithinAt
  have dc:=J.continuousOn_derivWithin (uniqueDiffOn_Ioi R) (by norm_num)
  have d':ContinuousOn (deriv (robinTheta μ κ a)) (Ioi R):=
    dc.congr (fun r hr=>(derivWithin_of_mem_nhds (Ioi_mem_nhds hr)).symm)
  exact continuousOn_id.mul d'

theorem robinTau_horizon_zero {R μ κ a:ℝ} (ra:R<a):
    Tendsto (robinTau μ κ a) (𝓝[>]R) (𝓝 0):=by
  apply (tendsto_const_nhds (x:=(0:ℝ))).congr'
  filter_upwards [Ioo_mem_nhdsGT ra] with r hr
  exact (robinTau_zero_below hr.2).symm

theorem robinTau_atTop_zero {μ κ a:ℝ} (mp:0<μ) (H:∀r≥a,0<robinEll μ κ r):
    Tendsto (robinTau μ κ a) atTop (𝓝 0):=by
  apply (show Tendsto (fun r=>-(robinTheta μ κ a r)^2) atTop (𝓝 0) by
    simpa using ((robinTheta_atTop (κ:=κ) (a:=a) mp).pow 2).neg).congr'
  filter_upwards [eventually_gt_atTop (a+1),eventually_gt_atTop (0:ℝ)] with r ra rp
  exact (robinTau_uv_eq rp mp H ra).symm

#print axioms robinTau_continuous_exterior
#print axioms robinTau_atTop_zero
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
