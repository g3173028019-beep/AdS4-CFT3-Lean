import AdS4CFT3.HydroElectricRNFiniteKHomogeneousHotDyonicLabCalibration
/-!
# Arbitrary metric-source homogeneous magnetic DC normal response

In the genuine potential/metric dictionary the original
electric representative's two optical Dirichlet sources
are μ x/(−s), μ y/(−s). A nonzero magnetic angle cancels
the electric Drude pole precisely, so both original gauge
normalizations and the two actual cubic metric normal
responses have finite closed-causal zero-frequency limits.
The expressions are derived from the exact physical graph,
not by ignoring the inverse metric current contacts.
-/
noncomputable section
set_option maxHeartbeats 300000
open Set Complex Real Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
open ExtremalLab

def hotMetricDCX (a:ℝ) (ha:0≤a) (hot:a<3) (c b:ℝ) (X Y:ℂ) (s:ℂ):ℂ:=
  (-(c:ℂ)*s*X-(b:ℂ)*opticalGreen a ha hot s*Y)/hotDyonicDen a ha hot c b s
def hotMetricDCY (a:ℝ) (ha:0≤a) (hot:a<3) (c b:ℝ) (X Y:ℂ) (s:ℂ):ℂ:=
  ((b:ℂ)*opticalGreen a ha hot s*X-(c:ℂ)*s*Y)/hotDyonicDen a ha hot c b s

lemma hot_original_scaled_source_identity {a:ℝ} (ha:0<a) (hot:a<3) {c b:ℝ}
    (angle:c^2+b^2=1) (b0:b≠0) {s:ℂ} (S:s∈closedRight) (s0:s≠0)
    (V Bx By ex ey:ℂ):
    let σ:=opticalSigma a ha.le hot s
    let X:=ex-(b:ℂ)*V*By
    let Y:=ey+(b:ℂ)*V*Bx
    dualMetricOrigX σ σ V V c b Bx By ex ey/(-s)=hotMetricDCX a ha.le hot c b X Y s∧
    dualMetricOrigY σ σ V V c b Bx By ex ey/(-s)=hotMetricDCY a ha.le hot c b X Y s:=by
  have p:=actual_optical_sigma_positive ha hot S s0
  have d:=ext_lab_den_nonzero p p angle
  have D:hotDyonicDen a ha.le hot c b s=s^2*labDen
      (opticalSigma a ha.le hot s) (opticalSigma a ha.le hot s) c b:=by
    unfold hotDyonicDen labDen opticalSigma
    field_simp [s0] <;>ring
  unfold dualMetricOrigX dualMetricOrigY metricOrigX metricOrigY hotMetricDCX hotMetricDCY
  rw [D]
  dsimp only
  unfold opticalSigma
  constructor <;>field_simp [s0] <;>ring

lemma hot_metric_scaled_sources_continuous {a:ℝ} (ha:0<a) (hot:a<3) {c b:ℝ}
    (angle:c^2+b^2=1) (b0:b≠0) (X Y:ℂ):
    ContinuousOn (hotMetricDCX a ha.le hot c b X Y) closedRight∧
    ContinuousOn (hotMetricDCY a ha.le hot c b X Y) closedRight:=by
  have G:ContinuousOn (opticalGreen a ha.le hot) closedRight:=(actual_optical_green_regular ha.le hot).1
  have S:ContinuousOn (fun s:ℂ=>s) closedRight:=continuousOn_id
  have D:ContinuousOn (hotDyonicDen a ha.le hot c b) closedRight:=
    ((S.pow 2).const_mul ((c:ℂ)^2)).add ((G.pow 2).const_mul ((b:ℂ)^2))
  have N:∀s∈closedRight,hotDyonicDen a ha.le hot c b s≠0:=
    fun s S=>actual_hot_dyonic_homogeneous_no_pole ha hot angle b0 S
  exact ⟨(((S.const_mul (-(c:ℂ))).mul_const X).sub ((G.const_mul (b:ℂ)).mul_const Y)).div D N,
    (((G.const_mul (b:ℂ)).mul_const X).sub ((S.const_mul (c:ℂ)).mul_const Y)).div D N⟩

lemma hot_metric_scaled_sources_DC_values {a:ℝ} (ha:0<a) (hot:a<3) (c:ℝ) {b:ℝ}
    (b0:b≠0) (X Y:ℂ):
    hotMetricDCX a ha.le hot c b X Y 0=Y/((b:ℂ)*(HomogeneousStatic.gamma a:ℂ))∧
      hotMetricDCY a ha.le hot c b X Y 0= -X/((b:ℂ)*(HomogeneousStatic.gamma a:ℂ)):=by
  have g0:(HomogeneousStatic.gamma a:ℂ)≠0:=ofReal_ne_zero.mpr (by unfold HomogeneousStatic.gamma;positivity)
  have B:(b:ℂ)≠0:=ofReal_ne_zero.mpr b0
  unfold hotMetricDCX hotMetricDCY hotDyonicDen
  rw [actual_optical_green_static ha.le hot]
  constructor <;>field_simp [g0,B] <;>ring

theorem actual_hot_dyonic_metric_DC_normal_sources {a μ:ℝ} (ha:0<a) (hot:a<3) {c b:ℝ}
    (angle:c^2+b^2=1) (b0:b≠0) (Bx By ex ey:ℂ):
    let V:=-(μ:ℂ)
    let X:=ex-(b:ℂ)*V*By
    let Y:=ey+(b:ℂ)*V*Bx
    let Cx:=fun s=>let σ:=opticalSigma a ha.le hot s
      (4/3:ℂ)*((μ:ℂ)*dualMetricOrigX σ σ V V c b Bx By ex ey/(-s))
    let Cy:=fun s=>let σ:=opticalSigma a ha.le hot s
      (4/3:ℂ)*((μ:ℂ)*dualMetricOrigY σ σ V V c b Bx By ex ey/(-s))
    Tendsto Cx (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0)
      (𝓝 ((4/3:ℂ)*(μ:ℂ)*(Y/((b:ℂ)*(HomogeneousStatic.gamma a:ℂ)))))∧
    Tendsto Cy (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0)
      (𝓝 ((4/3:ℂ)*(μ:ℂ)*(-X/((b:ℂ)*(HomogeneousStatic.gamma a:ℂ))))) :=by
  let V:=-(μ:ℂ)
  let X:=ex-(b:ℂ)*V*By
  let Y:=ey+(b:ℂ)*V*Bx
  obtain ⟨CX,CY⟩:=hot_metric_scaled_sources_continuous ha hot angle b0 X Y
  obtain ⟨HX,HY⟩:=hot_metric_scaled_sources_DC_values ha hot c b0 X Y
  have S:(0:ℂ)∈closedRight:=by simp [closedRight]
  have Jfilter:𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0≤𝓝[closedRight] 0:=nhdsWithin_mono _ inter_subset_left
  have TX:=((CX 0 S).tendsto.const_mul ((4/3:ℂ)*(μ:ℂ))).mono_left Jfilter
  have TY:=((CY 0 S).tendsto.const_mul ((4/3:ℂ)*(μ:ℂ))).mono_left Jfilter
  rw [HX] at TX
  rw [HY] at TY
  refine ⟨TX.congr' ?_,TY.congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with s J
    have s0:s≠0:=by simpa using J.2
    obtain ⟨H,_⟩:=hot_original_scaled_source_identity ha hot angle b0 J.1 s0 V Bx By ex ey
    dsimp only
    rw [←H]
    ring
  · filter_upwards [self_mem_nhdsWithin] with s J
    have s0:s≠0:=by simpa using J.2
    obtain ⟨_,H⟩:=hot_original_scaled_source_identity ha hot angle b0 J.1 s0 V Bx By ex ey
    dsimp only
    rw [←H]
    ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
