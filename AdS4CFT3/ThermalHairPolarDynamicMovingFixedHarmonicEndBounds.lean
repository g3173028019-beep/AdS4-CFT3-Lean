import AdS4CFT3.ThermalHairPolarDynamicJointFixedAngularEndBounds
import AdS4CFT3.ThermalHairPolarDynamicMovingFixedHarmonicCoordinates
import AdS4CFT3.ThermalHairPolarDynamicPhysicalAngularFamily

/-! # True moving exterior fixed-harmonic joint potential end packets

The original physical areal chart at fixed λ carries all
the same joint regular-tip and BF UV rates as the zero-angle
geometry. Transport the actual normalized Robin coefficients
and spectral Gram at both open ends, using the genuine
radial position and supported inverse-log cutoff.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
open Filter Set
open scoped Topology

theorem moving_fixed_harmonic_joint_end_bounds
    {X:Type*} [TopologicalSpace X] {P:X→PhysicalWeylProblem} {b:X} {g lam μ κ a C:ℝ}
    (gp:0<g) (lp:0<lam) (mp:0<μ)
    (coupling:∀s,(P s).g=g)
    (R:ContinuousAt (fun s=>(P s).R) b) (Rp:0<(P b).R) (Ra:(P b).R<a)
    (cut:∀r≥a,0<robinEll μ κ r)
    (B:∀s,WeylBackground ((P s).withHarmonic lam))
    (tip0:Tendsto (movingZeroAngleCoordinates P) (𝓝 b ×ˢ 𝓝[>](0:ℝ)) (𝓝 (baldFixedAngularTip 0)))
    (UV:Tendsto (movingZeroAngleCoordinates P) (𝓝 b ×ˢ atTop) (𝓝 (uvOrigin 0)))
    (C1:1≤C)
    (F0:∀ᶠ w:X×ℝ in 𝓝 b ×ˢ atTop,|movingZeroAngleCoordinates P w 1-movingZeroAngleCoordinates P w 0|≤C*movingZeroAngleCoordinates P w 5)
    (M0:∀ᶠ w:X×ℝ in 𝓝 b ×ˢ atTop,|movingZeroAngleCoordinates P w 6+9/4|≤C*movingZeroAngleCoordinates P w 5)
    (P3:Tendsto (fun w=>movingPhysicalRadius P w*(movingZeroAngleCoordinates P w 3)^3) (𝓝 b ×ˢ atTop) (𝓝 0))
    (P2Q:Tendsto (fun w=>movingPhysicalRadius P w*(movingZeroAngleCoordinates P w 3)^2*movingZeroAngleCoordinates P w 4)
      (𝓝 b ×ˢ atTop) (𝓝 0)):
    let x:=movingFixedHarmonicCoordinates P lam
    let q:=fun w=>fromCoordinates g lam (x w)
    let r:=movingPhysicalRadius P
    let theta:=movingAngularTheta P μ κ a
    let tau:=movingAngularTau P μ κ a
    JointPhysicalPotentialEnd (𝓝 b ×ˢ 𝓝[>](0:ℝ))
      (fun w=>normalizedGrav (q w)) (fun w=>robinNormalizedMixed (q w) (r w) (theta w))
      (fun w=>robinNormalizedScalar (q w) (r w) (theta w) (tau w))
      (fun w=>gramLeading (q w)) (fun w=>gramMix (q w) (r w)) ∧
    JointPhysicalPotentialEnd (𝓝 b ×ˢ atTop)
      (fun w=>normalizedGrav (q w)) (fun w=>robinNormalizedMixed (q w) (r w) (theta w))
      (fun w=>robinNormalizedScalar (q w) (r w) (theta w) (tau w))
      (fun w=>gramLeading (q w)) (fun w=>gramMix (q w) (r w)):=by
  dsimp only
  let x:=movingFixedHarmonicCoordinates P lam
  let q:=fun w=>fromCoordinates g lam (x w)
  let r:=movingPhysicalRadius P
  let theta:=movingAngularTheta P μ κ a
  let tau:=movingAngularTau P μ κ a
  let Ti:Filter (X×ℝ):=𝓝 b ×ˢ 𝓝[>](0:ℝ)
  let U:Filter (X×ℝ):=𝓝 b ×ˢ atTop
  have RT:=moving_physical_radius_joint_tip R
  have RU:=moving_physical_radius_joint_UV R
  have Xt:=moving_fixed_harmonic_joint_tip tip0 lam
  have Xu:=moving_fixed_harmonic_joint_UV UV lam
  have Th:Tendsto theta U (𝓝 0):=(robinTheta_atTop mp).comp RU
  have cutt:∀ᶠ w in Ti,theta w=0∧tau w=0:=by
    filter_upwards [RT.eventually (Iio_mem_nhds Ra)] with w hr
    exact ⟨robinTheta_zero_below hr.le,robinTau_zero_below hr⟩
  have Tau:∀ᶠ w in U,tau w=-(theta w)^2:=by
    filter_upwards [RU.eventually (eventually_gt_atTop (0:ℝ)),RU.eventually (eventually_gt_atTop (a+1))] with w rp ra
    exact robinTau_uv_eq rp mp cut ra
  have rho:∀ᶠ w in U,x w 5=(r w)⁻¹^2:=Eventually.of_forall fun _=>rfl
  have A:∀ᶠ w in Ti,Nondegenerate (q w):=by
    filter_upwards [(tendsto_snd:Tendsto (Prod.snd:X×ℝ→ℝ) Ti (𝓝[>](0:ℝ))).eventually (self_mem_nhdsWithin:Ioi (0:ℝ)∈𝓝[>](0:ℝ))] with w ht
    change 0<w.2 at ht
    have hr:(P w.1).R<r w:=by change (P w.1).R<(P w.1).R+w.2;linarith
    have eq:x w=physicalCoordinates ((P w.1).withHarmonic lam).d ((P w.1).withHarmonic lam).s
      ((P w.1).withHarmonic lam).Z ((P w.1).withHarmonic lam).p ((P w.1).withHarmonic lam).b
      ((P w.1).withHarmonic lam).M ((P w.1).withHarmonic lam).g ((P w.1).withHarmonic lam).lam (r w):=rfl
    have H:=(B w.1).exterior.chart _ hr
    change Nondegenerate (fromCoordinates (P w.1).g lam (x w)) at H
    rw [coupling w.1] at H
    exact H
  let q0:=fromCoordinates g lam (baldFixedAngularTip lam)
  have l2:lam+2≠0:=by positivity
  have N:Tip.NondegenerateTip q0:=by
    refine ⟨by norm_num [q0,fromCoordinates,baldFixedAngularTip],?_,gp.ne',lp.ne',l2,?_⟩
    · exact l2
    · simpa [q0,T,fromCoordinates,baldFixedAngularTip] using l2
  have f:q0.F=0:=rfl
  have kg:q0.d*q0.Q=q0.P*E q0*q0.rho:=by simp [q0,fromCoordinates,baldFixedAngularTip]
  have I:=joint_fixed_angle_tip_potential_end gp lp Rp Xt RT N f kg A cutt
  have J:=joint_fixed_angle_UV_potential_end gp lp Xu RU Th C1 rho
    (show ∀ᶠ w in U,|x w 1-x w 0|≤C*x w 5 from F0)
    (show ∀ᶠ w in U,|x w 6+9/4|≤C*x w 5 from M0) Tau
    (show Tendsto (fun w=>r w*(x w 3)^3) U (𝓝 0) from P3)
    (show Tendsto (fun w=>r w*(x w 3)^2*x w 4) U (𝓝 0) from P2Q)
  exact ⟨I,J⟩

#print axioms moving_fixed_harmonic_joint_end_bounds
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular

