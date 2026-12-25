import AdS4CFT3.ThermalHairPolarDynamicJointFixedAngularPotentialEnds
import AdS4CFT3.ThermalHairPolarDynamicJointScalarNormalizedBound

/-! # Joint fixed-angle physical potential bounds at both regular ends

A uniform lower comparison for a nearby family requires
the three normalized potential entries bounded and the
completed-square Gram leading factor positively bounded
away from zero, including the actual moving horizon and
the conformal BF boundary. The exact fixed-angle joint
potential limits and scalar quotient estimates supply
these end bounds before the compact middle annulus.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter
open scoped Topology

structure JointPhysicalPotentialEnd {X:Type*} (F:Filter X)
    (a b c A m:X→ℝ):Prop where
  grav : ∃K:ℝ,0≤K∧∀ᶠ w in F,‖a w‖≤K
  mixed : ∃K:ℝ,0≤K∧∀ᶠ w in F,‖b w‖≤K
  scalar : ∃K:ℝ,0≤K∧∀ᶠ w in F,‖c w‖≤K
  gram : ∃k:ℝ,0<k∧∀ᶠ w in F,k≤A w
  mix : ∃K:ℝ,0≤K∧∀ᶠ w in F,‖m w‖≤K

theorem joint_eventually_bounded_from_limit {X:Type*} {F:Filter X} {f:X→ℝ} {c:ℝ}
    (H:Tendsto f F (𝓝 c)):
    ∃K:ℝ,0≤K∧∀ᶠ w in F,‖f w‖≤K:=by
  refine ⟨‖c‖+1,by positivity,?_⟩
  exact (H.norm.eventually (Iio_mem_nhds (lt_add_one _))).mono fun _ h=>h.le

theorem joint_eventually_positive_floor_from_limit {X:Type*} {F:Filter X} {f:X→ℝ} {c:ℝ}
    (cp:0<c) (H:Tendsto f F (𝓝 c)):
    ∃k:ℝ,0<k∧∀ᶠ w in F,k≤f w:=
  ⟨c/2,half_pos cp,(H.eventually (Ioi_mem_nhds (half_lt_self cp))).mono fun _ h=>h.le⟩

theorem joint_fixed_angle_UV_potential_end {X:Type*} {F:Filter X} {g l C:ℝ}
    {x:X → Coordinates} {r theta tau:X→ℝ}
    (gp:0<g) (lp:0<l)
    (H:Tendsto x F (𝓝 (uvOrigin l))) (R:Tendsto r F atTop)
    (Th:Tendsto theta F (𝓝 0)) (C1:1≤C)
    (rho:∀ᶠ w in F,x w 5=(r w)⁻¹^2)
    (F0:∀ᶠ w in F,|x w 1-x w 0|≤C*x w 5)
    (M0:∀ᶠ w in F,|x w 6+9/4|≤C*x w 5)
    (Tau:∀ᶠ w in F,tau w=-(theta w)^2)
    (P3:Tendsto (fun w=>r w*(x w 3)^3) F (𝓝 0))
    (P2Q:Tendsto (fun w=>r w*(x w 3)^2*x w 4) F (𝓝 0)):
    let q:=fun w=>fromCoordinates g l (x w)
    JointPhysicalPotentialEnd F (fun w=>normalizedGrav (q w))
      (fun w=>robinNormalizedMixed (q w) (r w) (theta w))
      (fun w=>robinNormalizedScalar (q w) (r w) (theta w) (tau w))
      (fun w=>gramLeading (q w)) (fun w=>gramMix (q w) (r w)):=by
  dsimp only
  let q:=fun w=>fromCoordinates g l (x w)
  let q0:=fromCoordinates g l (uvOrigin l)
  have l2:l+2≠0:=by positivity
  have nd:=uv_origin_nondegenerate g l gp.ne' lp.ne' l2
  have Hgrav:ContinuousAt (fun y=>deformedV11normalized (fromCoordinates g l y)) (uvOrigin l):=
    (regular_normalized_potentials g l (uvOrigin l) nd).1.continuousAt
  have J:=tendsto_pi_nhds.mp H
  have f0:Tendsto (fun w=>(q w).F) F (𝓝 1):=J 1
  have grav:Tendsto (fun w=>normalizedGrav (q w)) F (𝓝 (deformedV11normalized q0)):=by
    simpa [normalizedGrav,Function.comp_def,q] using f0.mul (Hgrav.tendsto.comp H)
  have mix:=joint_robin_mixed_UV_zero gp.ne' lp.ne' l2 H R Th rho P3 P2Q
  have scalar:=joint_robin_scalar_UV_bound gp.ne' lp.ne' l2 H R Th C1 rho F0 M0 Tau
  have G:=joint_gram_leading_limit (g:=g) (l:=l) H (show (uvOrigin l) 2≠0 from l2)
  have positive:0<gramLeading q0:=by
    dsimp [q0,gramLeading,fromCoordinates,uvOrigin]
    positivity
  have E:Tendsto (fun w=>x w 2) F (𝓝 (l+2)):=J 2
  have D:Tendsto (fun w=>x w 0) F (𝓝 1):=J 0
  have P:Tendsto (fun w=>x w 3) F (𝓝 0):=J 3
  have ri:Tendsto (fun w=>(r w)⁻¹) F (𝓝 0):=tendsto_inv_atTop_zero.comp R
  have Gm:Tendsto (fun w=>gramMix (q w) (r w)) F (𝓝 0):=by
    apply (show Tendsto (fun w=>(x w 0*l*x w 3/x w 2)*(r w)⁻¹) F (𝓝 0) by
      simpa [Pi.div_def] using ((((D.mul_const l).mul P).div E l2).mul ri)).congr'
    filter_upwards with w
    unfold gramMix
    dsimp [q,fromCoordinates]
    ring
  exact ⟨joint_eventually_bounded_from_limit grav,joint_eventually_bounded_from_limit mix,scalar,
    joint_eventually_positive_floor_from_limit positive G,joint_eventually_bounded_from_limit Gm⟩

theorem joint_fixed_angle_tip_potential_end {X:Type*} {F:Filter X} {g l r0:ℝ}
    {x:X → Coordinates} {x0:Coordinates} {r theta tau:X→ℝ}
    (gp:0<g) (lp:0<l) (rp:0<r0)
    (H:Tendsto x F (𝓝 x0)) (R:Tendsto r F (𝓝 r0))
    (N:Tip.NondegenerateTip (fromCoordinates g l x0))
    (f:(fromCoordinates g l x0).F=0)
    (reg:(fromCoordinates g l x0).d*(fromCoordinates g l x0).Q=
      (fromCoordinates g l x0).P*E (fromCoordinates g l x0)*(fromCoordinates g l x0).rho)
    (A:∀ᶠ w in F,Nondegenerate (fromCoordinates g l (x w)))
    (cut:∀ᶠ w in F,theta w=0∧tau w=0):
    let q:=fun w=>fromCoordinates g l (x w)
    JointPhysicalPotentialEnd F (fun w=>normalizedGrav (q w))
      (fun w=>robinNormalizedMixed (q w) (r w) (theta w))
      (fun w=>robinNormalizedScalar (q w) (r w) (theta w) (tau w))
      (fun w=>gramLeading (q w)) (fun w=>gramMix (q w) (r w)):=by
  dsimp only
  let q:=fun w=>fromCoordinates g l (x w)
  let q0:=fromCoordinates g l x0
  obtain ⟨ga,gb,gc⟩:=joint_tip_weighted_potential_zero H N f reg A
  have m:Tendsto (fun w=>robinNormalizedMixed (q w) (r w) (theta w)) F (𝓝 0):=by
    apply (show Tendsto (fun w=>r w*((q w).F*correctedV12 (q w))) F (𝓝 0) by simpa using R.mul gb).congr'
    filter_upwards [cut] with w ⟨a,b⟩
    unfold robinNormalizedMixed
    rw [a,(robin_zero_shift (q w)).2]
    ring
  have s:Tendsto (fun w=>robinNormalizedScalar (q w) (r w) (theta w) (tau w)) F (𝓝 0):=by
    apply (show Tendsto (fun w=>(r w)^2*((q w).F*correctedV22scaled (q w))) F (𝓝 0) by simpa using (R.pow 2).mul gc).congr'
    filter_upwards [cut] with w ⟨a,b⟩
    unfold robinNormalizedScalar
    rw [a,b,(robin_zero_shift (q w)).1]
    ring
  have G:=joint_gram_leading_limit (g:=g) (l:=l) H (show x0 2≠0 from N.ell)
  have pos:0<gramLeading q0:=gramLeading_pos q0 N.lapse N.ell lp
  have M:=joint_gram_mix_limit (g:=g) (l:=l) H R rp.ne' (show x0 2≠0 from N.ell)
  exact ⟨joint_eventually_bounded_from_limit ga,joint_eventually_bounded_from_limit m,joint_eventually_bounded_from_limit s,
    joint_eventually_positive_floor_from_limit pos G,joint_eventually_bounded_from_limit M⟩

#print axioms joint_fixed_angle_UV_potential_end
#print axioms joint_fixed_angle_tip_potential_end
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale

