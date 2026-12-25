import AdS4CFT3.ThermalHairHomogeneousLegacyArealBackgroundSpeed

/-! # The original real nonlinear blackening has the true mixed radial/parameter jet

The genuine original real chart F(s,r)=r²−1−2m(s,r)/r
is jointly C² on every old exterior point because the original
mass chart is. Its ordinary radial parameter derivative thus
equals the radial derivative of the true original Eulerian
blackening −2 δm/r by the original named mixed derivative
theorem. This supplies the true thermal gravity parameter jet
without assigning a second independent metric variation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open scoped Topology ContDiff

def legacyOriginalBlackChart (m:QBFArealChart→ℝ) (x:QBFArealChart):ℝ:=
  qBFMetricBlack m x.1 x.2

theorem legacyOriginalBlackChart_smooth
    {m:QBFArealChart→ℝ} {t r:ℝ} (hn:r≠0) (H:ContDiffAt ℝ 2 m (t,r)):
    ContDiffAt ℝ 2 (legacyOriginalBlackChart m) (t,r):=by
  change ContDiffAt ℝ 2 (fun x:QBFArealChart=>x.2^2-1-2*m x/x.2) (t,r)
  fun_prop (disch:=exact hn)

theorem legacyOriginalBlackChart_param
    {m:QBFArealChart→ℝ} {t r:ℝ} (rn:r≠0) (H:ContDiffAt ℝ 2 m (t,r)):
    qBFParamPartial (legacyOriginalBlackChart m) t r= -2*qBFParamPartial m t r/r:=by
  have V:=qBFparam_slice_jet ((legacyOriginalBlackChart_smooth rn H).differentiableAt (by norm_num))
  have D:=qBFMetricBlack_param (H.differentiableAt (by norm_num))
  simpa only [neg_mul,neg_div] using V.unique D

theorem legacy_original_blackening_mixed_jet
    {R γ t:ℝ} {V v1 v2:ℝ→ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (A:QBFArealEquilibria R γ t V v1 v2 m χ φ mom) {r:ℝ} (hr:R<r):
    HasDerivAt (fun s=>deriv (qBFMetricBlack m s) r)
      (deriv (fun x:ℝ=> -2*qBFParamPartial m t x/x) r) t:=by
  let B:=legacyOriginalBlackChart m
  have H:ContDiffAt ℝ 2 B (t,r):=legacyOriginalBlackChart_smooth (A.radius.trans hr).ne' (A.massSmooth r hr)
  have E:qBFParamPartial B t=ᶠ[𝓝 r] (fun x:ℝ=> -2*qBFParamPartial m t x/x):=by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact legacyOriginalBlackChart_param (A.radius.trans hx).ne' (A.massSmooth x hx)
  have dm:deriv (fun x:ℝ=> -2*qBFParamPartial m t x/x) r=qBFMixedCoeff B t r:=
    ((qBFpartial_r_of_s_jet H).congr_of_eventuallyEq E.symm).deriv
  have C:ContinuousAt (fun s:ℝ=>(s,r)) t:=continuous_id.continuousAt.prodMk continuousAt_const
  have K:∀ᶠ s in 𝓝 t,ContDiffAt ℝ 2 B (s,r):=C.tendsto.eventually (H.eventually (by norm_num))
  have U:(fun s=>deriv (qBFMetricBlack m s) r)=ᶠ[𝓝 t](fun s=>qBFRadPartial B s r):=by
    filter_upwards [K] with s hs
    exact (qBFrad_slice_jet (hs.differentiableAt (by norm_num))).deriv
  exact ((qBFpartial_s_of_r_jet H).congr_of_eventuallyEq U).congr_deriv dm.symm

#print axioms legacy_original_blackening_mixed_jet
end AdS4CFT3.Scalar.Thermal.Homogeneous
