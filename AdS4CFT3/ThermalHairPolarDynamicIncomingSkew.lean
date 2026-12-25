import AdS4CFT3.ThermalHairPolarDynamicOffaxisPencil

/-! Same-frequency bilinear canonical Wronskian and incoming isotropy. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Set Filter Complex
open scoped Topology

def canonicalSkew (u v:Canonical):ℂ:=
  u.x*v.p-u.p*v.x+(u.y*v.q-u.q*v.y)

theorem pencil_skew_derivative_cancel (A:RealBlocks) (K:SpectralWeight) (q:ℂ) (u v:Canonical):
    canonicalSkew (spectralVelocity A K q u) v+canonicalSkew u (spectralVelocity A K q v)=0:=by
  dsimp [canonicalSkew,spectralVelocity,canonicalVelocity]
  ring

theorem pencil_skew_constant_jet {R:ℝ} {A:ℝ→RealBlocks} {K:ℝ→SpectralWeight} {q:ℂ}
    {u v:ℝ→Canonical} (U:PencilPath R A K q u) (V:PencilPath R A K q v)
    {r:ℝ} (hr:R<r):
    HasDerivAt (fun t=>canonicalSkew (u t) (v t)) 0 r:=by
  have a:=((U.xpos r hr).fun_mul (V.ppos r hr)).fun_sub ((U.ppos r hr).fun_mul (V.xpos r hr))
  have b:=((U.ypos r hr).fun_mul (V.qpos r hr)).fun_sub ((U.qpos r hr).fun_mul (V.ypos r hr))
  change HasDerivAt (fun t=> (u t).x*(v t).p-(u t).p*(v t).x+((u t).y*(v t).q-(u t).q*(v t).y)) 0 r
  apply (a.fun_add b).congr_deriv
  have h:=pencil_skew_derivative_cancel (A r) (K r) q (u r) (v r)
  dsimp [canonicalSkew] at h
  linear_combination h

structure CanonicalIncoming (R:ℝ) (u:ℝ→Canonical):Prop where
  x : Tendsto (fun r=>(u r).x) (𝓝[>]R) (𝓝 0)
  y : Tendsto (fun r=>(u r).y) (𝓝[>]R) (𝓝 0)
  p : Tendsto (fun r=>(u r).p) (𝓝[>]R) (𝓝 0)
  q : Tendsto (fun r=>(u r).q) (𝓝[>]R) (𝓝 0)

theorem incoming_pair_tip_zero {R:ℝ} {u v:ℝ→Canonical} (U:CanonicalIncoming R u)
    (V:CanonicalIncoming R v):
    Tendsto (fun r=>canonicalSkew (u r) (v r)) (𝓝[>]R) (𝓝 0):=by
  unfold canonicalSkew
  simpa only [zero_mul,sub_zero,add_zero] using
    (((U.x.mul V.p).sub (U.p.mul V.x)).add ((U.y.mul V.q).sub (U.q.mul V.y)))

theorem incoming_pencil_isotropic {R:ℝ} {A:ℝ→RealBlocks} {K:ℝ→SpectralWeight} {q:ℂ}
    {u v:ℝ→Canonical} (U:PencilPath R A K q u) (V:PencilPath R A K q v)
    (I:CanonicalIncoming R u) (J:CanonicalIncoming R v):
    ∀r>R,canonicalSkew (u r) (v r)=0:=by
  let F:=fun r=>canonicalSkew (u r) (v r)
  have hD(r:ℝ)(hr:R<r):HasDerivAt F 0 r:=pencil_skew_constant_jet U V hr
  have equal(r t:ℝ)(hr:R<r)(ht:R<t):F r=F t:=by
    apply isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi _ _ hr ht
    · exact fun r hr=>(hD r hr).differentiableAt.differentiableWithinAt
    · exact fun r hr=>(hD r hr).deriv
  intro r hr
  have L:Tendsto F (𝓝[>]R) (𝓝 (F r)):=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact equal r t hr ht)
  exact tendsto_nhds_unique L (incoming_pair_tip_zero I J)

#print axioms incoming_pencil_isotropic

end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
