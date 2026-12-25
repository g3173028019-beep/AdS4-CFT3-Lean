import AdS4CFT3.ThermalHairPolarDynamicJointFixedAngularUVMixed
import AdS4CFT3.ThermalHairPolarDynamicJointSmoothFaceQuotientBound

/-! Exact true joint BF Robin scalar-face quotient bound,
with the same Lipschitz face cancellation at a common
background/frequency/radial limit. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter
open scoped Topology

set_option maxHeartbeats 400000 in
theorem joint_robin_scalar_UV_scaled_quotient_bound {X:Type*} {F:Filter X} {g l C:ℝ}
    {x:X → Coordinates} {r theta:X→ℝ}
    (gn:g≠0) (ln:l≠0) (l2:l+2≠0)
    (H:Tendsto x F (𝓝 (uvOrigin l))) (R:Tendsto r F atTop)
    (Th:Tendsto theta F (𝓝 0)) (C1:1≤C)
    (rho:∀ᶠ w in F,x w 5=(r w)⁻¹^2)
    (F0:∀ᶠ w in F,|x w 1-x w 0|≤C*x w 5)
    (M0:∀ᶠ w in F,|x w 6+9/4|≤C*x w 5):
    ∃K:ℝ,0≤K∧∀ᶠ w in F,
      ‖robinV22scaled (fromCoordinates g l (x w)) (theta w)/x w 5‖≤K:=by
  let u:X→RobinCoordinates:=fun w=>(x w,theta w)
  let v:X→RobinCoordinates:=fun w=>(bfProjection (x w),theta w)
  have U:Tendsto u F (𝓝 (uvOrigin l,0)):=H.prodMk_nhds Th
  have Y:=joint_bf_projection_limit H
  have V:Tendsto v F (𝓝 (uvOrigin l,0)):=Y.prodMk_nhds Th
  have N:=joint_coordinate_nondegenerate gn ln l2 Y
  have Z:∀ᶠ w in F,robinCoordinateScalar g l (v w)=0:=N.mono fun w h=>robin_face_projection_zero g l (theta w) (x w) h
  have P:∀ᶠ w in F,0<x w 5:=by
    filter_upwards [rho,R.eventually (eventually_gt_atTop (0:ℝ))] with w rw rp
    rw [rw];positivity
  have B:∀ᶠ w in F,‖u w-v w‖≤C*x w 5:=by
    filter_upwards [P,F0,M0] with w p f m
    exact robin_face_projection_distance (x w) (theta w) C C1 p.le f m
  have sc:ContDiffAt ℝ 1 (robinCoordinateScalar g l) (uvOrigin l,0):=
    robin_scalar_smooth g l (uvOrigin l,0) (uv_origin_nondegenerate g l gn ln l2)
  have cp:0≤C:=zero_le_one.trans C1
  have Q:∃K:ℝ,0≤K∧∀ᶠ w in F,‖robinCoordinateScalar g l (u w)/x w 5‖≤K:=
    joint_smooth_BF_face_quotient_bounded (X:=X) (E:=RobinCoordinates) (F:=F)
      (f:=robinCoordinateScalar g l) (a:=(uvOrigin l,0)) (x:=u) (y:=v) (rho:=fun w=>x w 5) (C:=C)
      sc U V Z P B cp
  simpa only [robinCoordinateScalar,u] using Q

#print axioms joint_robin_scalar_UV_scaled_quotient_bound
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
