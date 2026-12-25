import AdS4CFT3.ThermalHairPolarDynamicFamilyJointRadialBounds
import AdS4CFT3.ThermalHairPolarDynamicGlobalWeightBound

/-! # One real spectral lower bound over a neighboring physical family

Uniform normalized potential entries and Gram mixing bounds,
plus a uniform positive leading Gram floor, imply one finite
spectral lower comparison C for all radii and all neighboring
backgrounds. The joint radial two-ended records retain the
actual coordinate-continuity/limit requirements; unlike the
previous fixed-background theorem, this C is not allowed to
depend on the chosen perturbed background. This is the
uniform family real-growth upper-bound ingredient.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Filter Set Complex
open scoped Topology

structure JointRadialBound {X:Type*} [TopologicalSpace X] (b:X) (f:X×ℝ→ℝ):Prop where
  interior:∀t>0,ContinuousAt f (b,t)
  tip:∃I:ℝ,0≤I∧∀ᶠ w:X×ℝ in 𝓝 b ×ˢ 𝓝[>](0:ℝ),‖f w‖≤I
  uv:∃U:ℝ,0≤U∧∀ᶠ w:X×ℝ in 𝓝 b ×ˢ atTop,‖f w‖≤U

structure JointRadialPositiveFloor {X:Type*} [TopologicalSpace X] (b:X) (f:X×ℝ→ℝ):Prop where
  interior:∀t>0,ContinuousAt f (b,t)
  reference:∀t>0,0<f (b,t)
  tip:∃I:ℝ,0<I∧∀ᶠ w:X×ℝ in 𝓝 b ×ˢ 𝓝[>](0:ℝ),I≤f w
  uv:∃U:ℝ,0<U∧∀ᶠ w:X×ℝ in 𝓝 b ×ˢ atTop,U≤f w

theorem JointRadialBound.uniform {X:Type*} [TopologicalSpace X] {b:X} {f:X×ℝ→ℝ}
    (H:JointRadialBound b f):
    ∃K:ℝ,0≤K∧∀ᶠ x in 𝓝 b,∀t>0,‖f (x,t)‖≤K:=by
  obtain ⟨I,ip,ir⟩:=H.tip
  obtain ⟨U,up,uv⟩:=H.uv
  exact family_radial_joint_uniform_bound H.interior ip up ir uv

theorem JointRadialPositiveFloor.uniform {X:Type*} [TopologicalSpace X] {b:X} {f:X×ℝ→ℝ}
    (H:JointRadialPositiveFloor b f):
    ∃m:ℝ,0<m∧∀ᶠ x in 𝓝 b,∀t>0,m≤f (x,t):=by
  obtain ⟨I,ip,ir⟩:=H.tip
  obtain ⟨U,up,uv⟩:=H.uv
  exact family_radial_joint_positive_floor H.interior H.reference ip up ir uv

theorem joint_radial_bound_from_joint_limits
    {X:Type*} [TopologicalSpace X] {b:X} {f:X×ℝ→ℝ} {a₀ a∞:ℝ}
    (C:∀t>0,ContinuousAt f (b,t))
    (IR:Tendsto f (𝓝 b ×ˢ 𝓝[>](0:ℝ)) (𝓝 a₀))
    (UV:Tendsto f (𝓝 b ×ˢ atTop) (𝓝 a∞)):
    JointRadialBound b f:=by
  refine ⟨C,⟨‖a₀‖+1,by positivity,?_⟩,⟨‖a∞‖+1,by positivity,?_⟩⟩
  · exact (IR.norm.eventually (Iio_mem_nhds (lt_add_one ‖a₀‖))).mono fun _ e=>e.le
  · exact (UV.norm.eventually (Iio_mem_nhds (lt_add_one ‖a∞‖))).mono fun _ e=>e.le

theorem joint_radial_positive_floor_from_positive_joint_limits
    {X:Type*} [TopologicalSpace X] {b:X} {f:X×ℝ→ℝ} {a₀ a∞:ℝ}
    (C:∀t>0,ContinuousAt f (b,t)) (ref:∀t>0,0<f (b,t)) (p₀:0<a₀) (p∞:0<a∞)
    (IR:Tendsto f (𝓝 b ×ˢ 𝓝[>](0:ℝ)) (𝓝 a₀))
    (UV:Tendsto f (𝓝 b ×ˢ atTop) (𝓝 a∞)):
    JointRadialPositiveFloor b f:=by
  refine ⟨C,ref,⟨a₀/2,half_pos p₀,?_⟩,⟨a∞/2,half_pos p∞,?_⟩⟩
  · exact (IR.eventually (Ioi_mem_nhds (half_lt_self p₀))).mono fun _ e=>e.le
  · exact (UV.eventually (Ioi_mem_nhds (half_lt_self p∞))).mono fun _ e=>e.le

theorem family_global_weighted_potential_lower
    {X:Type*} [TopologicalSpace X] {b₀:X}
    {a b c A eta:X×ℝ→ℝ} {G:ℝ} (gp:0<G)
    (BA:JointRadialBound b₀ a) (BB:JointRadialBound b₀ b) (BC:JointRadialBound b₀ c)
    (W:JointRadialPositiveFloor b₀ A) (E:JointRadialBound b₀ eta):
    ∃C:ℝ,0≤C∧∀ᶠ x in 𝓝 b₀,∀t>0,∀Y Z:ℂ,
      -C*(A (x,t)*normSq Y+G*normSq (Z+(eta (x,t):ℂ)*Y))≤twoPotential (a (x,t)) (b (x,t)) (c (x,t)) Y Z:=by
  obtain ⟨aB,ap,a0⟩:=BA.uniform
  obtain ⟨bB,bp,b0⟩:=BB.uniform
  obtain ⟨cB,cp,c0⟩:=BC.uniform
  obtain ⟨m,mp,M⟩:=W.uniform
  obtain ⟨eB,ep,E0⟩:=E.uniform
  let K:=max (max aB bB) cB
  have kp:0≤K:=cp.trans (le_max_right _ _)
  let δ:=min (m/(1+2*eB^2)) (G/2)
  have d:0<δ:=lt_min (div_pos mp (by positivity)) (half_pos gp)
  have d1:δ*(1+2*eB^2)≤m:=(le_div_iff₀ (by positivity :0<1+2*eB^2)).mp (min_le_left _ _)
  have d2:2*δ≤G:=by linarith [min_le_right (m/(1+2*eB^2)) (G/2)]
  refine ⟨2*K/δ,by positivity,?_⟩
  filter_upwards [a0,b0,c0,M,E0] with x aa bb cc mm ee
  intro t tp Y Z
  have P:0<A (x,t):=mp.trans_le (mm t tp)
  have aK:|a (x,t)|≤K:=(aa t tp).trans ((le_max_left aB bB).trans (le_max_left _ _))
  have bK:|b (x,t)|≤K:=(bb t tp).trans ((le_max_right aB bB).trans (le_max_left _ _))
  have cK:|c (x,t)|≤K:=(cc t tp).trans (le_max_right _ _)
  exact normalized_potential_weight_comparison kp aK bK cK P gp ep (ee t tp) d (d1.trans (mm t tp)) d2 Y Z

#print axioms family_global_weighted_potential_lower
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
