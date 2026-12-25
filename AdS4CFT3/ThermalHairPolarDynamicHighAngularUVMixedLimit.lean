import AdS4CFT3.ThermalHairPolarDynamicHighAngularUVScalarLimit
import AdS4CFT3.ThermalHairPolarDynamicHighAngularCompact

/-!
# Joint high-angle BF mixed limit and uniform UV positivity

The normalized high-harmonic potential extends to the joint
UV/large angle endpoint as diag(2,2γ). The mixed entry
uses the exact cubic UV face factor and the O(rho) finite
radial displacement; the scalar entry uses strict face
control. The proof permits a nonzero background BF
logarithmic source, not just the bald branch.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
open Filter Set
open scoped Topology

theorem high_angular_mixed_face_limit {ι:Type*} {l:Filter ι} {x:ι→AngularFaceCoordinates}
    {r:ι→ℝ} {g:ℝ} (gp:0<g) (X:Tendsto x l (𝓝 angularUVOrigin))
    (N:∀ᶠ i in l,0≤uvAngle (x i))
    (P3:Tendsto (fun i=>r i*((x i).1.1 3)^3) l (𝓝 0))
    (P2Q:Tendsto (fun i=>r i*((x i).1.1 3)^2*(x i).1.1 4) l (𝓝 0)):
    Tendsto (fun i=>r i*angularMixed g (angularRhoProjection (x i))) l (𝓝 0):=by
  let U:=uvBackground g angularUVOrigin
  let B:=fun i=>uvBackground g (x i)
  let n:=fun i=>uvAngle (x i)
  let th:=fun i=>uvTheta (x i)
  have J:=UV_joint g X
  have d:0<U.d:=by norm_num [U,UV_d_origin]
  have f:0<U.F:=by norm_num [U,UV_F_origin]
  have e:0<ellBar U 0:=by simpa [ellBar] using d
  have t:0<totalBar U 0:=by simpa [totalBar,ellBar] using d
  obtain ⟨_,_,p,q⟩:=angular_UV_smooth g gp
  have pc:=p.continuousAt.tendsto.comp X
  have qc:=q.continuousAt.tendsto.comp X
  have L:Tendsto (fun i=>(n i)^2*(r i*((x i).1.1 3)^3*mixedFaceP (B i) (n i) (th i)+
      r i*((x i).1.1 3)^2*(x i).1.1 4*mixedFaceQ (B i) (n i))) l (𝓝 0):=by
    simpa only [zero_mul,zero_add,mul_zero,Function.comp_apply] using (J.n0.pow 2).mul ((P3.mul pc).add (P2Q.mul qc))
  apply L.congr'
  filter_upwards [N,J.d.eventually (Ioi_mem_nhds d),J.F.eventually (Ioi_mem_nhds f),
    (joint_ell J).eventually (Ioi_mem_nhds e),(joint_total J).eventually (Ioi_mem_nhds t)] with i ni di fi ei ti
  unfold angularMixed
  rw [angularRho_projection_background]
  change _=r i*mBar (atUVFace (B i)) (n i) (th i)
  rw [angular_mixed_face_factored (B i) (n i) (th i) ni di fi gp ei ti]
  dsimp [B,uvBackground]
  ring

theorem high_angular_mixed_remainder_limit {ι:Type*} {l:Filter ι} {x:ι→AngularFaceCoordinates}
    {r:ι→ℝ} {g:ℝ} (gp:0<g) (X:Tendsto x l (𝓝 angularUVOrigin))
    (R:∀ᶠ i in l,0≤r i)
    (small:Tendsto (fun i=>r i*|(x i).1.1 5|) l (𝓝 0)):
    Tendsto (fun i=>r i*(angularMixed g (x i)-angularMixed g (angularRhoProjection (x i)))) l (𝓝 0):=by
  let y:=fun i=>angularRhoProjection (x i)
  have Y:Tendsto y l (𝓝 angularUVOrigin):=angularRho_projection_limit X
  have C:ContDiffAt ℝ 1 (angularMixed g) angularUVOrigin:=(angular_UV_smooth g gp).2.1
  obtain ⟨k,s,hs,K⟩:=C.exists_lipschitzOnWith
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _
    (show Tendsto (fun i=>(k:ℝ)*(r i*|(x i).1.1 5|)) l (𝓝 0) by
      simpa only [mul_zero] using small.const_mul (k:ℝ))
  filter_upwards [X.eventually hs,Y.eventually hs,R] with i u v rp
  have h:=K.dist_le_mul (x i) u (y i) v
  rw [dist_eq_norm,dist_eq_norm] at h
  rw [show ‖x i-y i‖=|(x i).1.1 5| from angularRho_projection_distance (x i)] at h
  rw [norm_mul,Real.norm_of_nonneg rp]
  calc _≤r i*((k:ℝ)*|(x i).1.1 5|):=mul_le_mul_of_nonneg_left h rp
    _=_:=by ring

theorem high_angular_UV_mixed_limit {ι:Type*} {l:Filter ι} {x:ι→AngularFaceCoordinates}
    {r:ι→ℝ} {g:ℝ} (gp:0<g) (X:Tendsto x l (𝓝 angularUVOrigin))
    (R:∀ᶠ i in l,0≤r i) (N:∀ᶠ i in l,0≤uvAngle (x i))
    (small:Tendsto (fun i=>r i*|(x i).1.1 5|) l (𝓝 0))
    (P3:Tendsto (fun i=>r i*((x i).1.1 3)^3) l (𝓝 0))
    (P2Q:Tendsto (fun i=>r i*((x i).1.1 3)^2*(x i).1.1 4) l (𝓝 0)):
    Tendsto (fun i=>r i*angularMixed g (x i)) l (𝓝 0):=by
  have A:=high_angular_mixed_face_limit gp X N P3 P2Q
  have B:=high_angular_mixed_remainder_limit gp X R small
  apply (show Tendsto (fun i=>r i*angularMixed g (angularRhoProjection (x i))+
    r i*(angularMixed g (x i)-angularMixed g (angularRhoProjection (x i)))) l (𝓝 0) by
      simpa only [zero_add] using A.add B).congr'
  filter_upwards with i
  ring

theorem high_angular_UV_positive {ι:Type*} {l:Filter ι} {x:ι→AngularFaceCoordinates}
    {r:ι→ℝ} {g C:ℝ} (gp:0<g) (X:Tendsto x l (𝓝 angularUVOrigin))
    (RP:∀ᶠ i in l,0<r i) (R:∀ᶠ i in l,(x i).1.1 5=(r i)⁻¹^2)
    (N:∀ᶠ i in l,0≤uvAngle (x i)) (C1:1≤C)
    (F:∀ᶠ i in l,|(x i).1.1 1-(x i).1.1 0|≤C*(x i).1.1 5)
    (M:∀ᶠ i in l,|(x i).1.1 6+9/4|≤C*(x i).1.1 5)
    (small:Tendsto (fun i=>r i*|(x i).1.1 5|) l (𝓝 0))
    (P3:Tendsto (fun i=>r i*((x i).1.1 3)^3) l (𝓝 0))
    (P2Q:Tendsto (fun i=>r i*((x i).1.1 3)^2*(x i).1.1 4) l (𝓝 0)):
    ∀ᶠ i in l,AngularPositive (uvBackground g (x i)) (uvAngle (x i)) (uvTheta (x i)) (-(uvTheta (x i))^2):=by
  let B:=fun i=>uvBackground g (x i)
  let n:=fun i=>uvAngle (x i)
  let th:=fun i=>uvTheta (x i)
  let U:=uvBackground g angularUVOrigin
  have J:=UV_joint g X
  have d:0<U.d:=by norm_num [U,UV_d_origin]
  have f:0<U.F:=by norm_num [U,UV_F_origin]
  have g0:0<U.g:=gp
  have H:=denominators_eventually_nonzero J d g0
  have G:=joint_grav_potential J d.ne' f.ne' g0.ne'
  have G0:gBar U 0=2:=by rw [high_angular_grav_leading U d.ne' f.ne' g0.ne'];norm_num [U,UV_d_origin,UV_rho_origin]
  have G':Tendsto (fun i=>gBar (B i) (n i)) l (𝓝 2):=G0 ▸ G
  have P:∀ᶠ i in l,0<(x i).1.1 5:=by
    filter_upwards [RP,R] with i rp e;rw [e];positivity
  have SM:=high_angular_BF_scalar_quotient gp X P N C1 F M
  have MM:=high_angular_UV_mixed_limit gp X (RP.mono fun _ h=>h.le) N small P3 P2Q
  have S:Tendsto (fun i=>(r i)^2*angularScalar g (x i)) l (𝓝 (2*g)):=by
    apply SM.congr'
    filter_upwards [R,RP] with i e rp
    rw [e]
    field_simp [rp.ne'] <;> ring
  have D:Tendsto (fun i=>gBar (B i) (n i)*((r i)^2*angularScalar g (x i))-
      (r i*angularMixed g (x i))^2) l (𝓝 (4*g)):=by
    convert (G'.mul S).sub (MM.pow 2) using 1 <;> ring
  filter_upwards [H,G'.eventually (Ioi_mem_nhds (by norm_num:(0:ℝ)<2)),
    D.eventually (Ioi_mem_nhds (by positivity:0<4*g)),RP] with i h a b rp
  refine ⟨h.1,h.2.1,h.2.2,a,?_⟩
  have B':0<(r i)^2*(gBar (B i) (n i)*sBar (B i) (n i) (th i) (-(th i)^2)-
      (mBar (B i) (n i) (th i))^2):=by
    convert b using 1
    unfold angularScalar angularMixed B n th
    ring
  exact pos_of_mul_pos_right B' (sq_nonneg _)

#print axioms high_angular_UV_positive
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
