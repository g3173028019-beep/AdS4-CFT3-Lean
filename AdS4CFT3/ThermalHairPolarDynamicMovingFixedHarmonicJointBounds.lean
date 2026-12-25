import AdS4CFT3.ThermalHairPolarDynamicJointFixedAngularInterior
import AdS4CFT3.ThermalHairPolarDynamicFamilyActualRobinPotentialBound

/-! # Exact moving fixed-harmonic physical joint Robin potential packet

At fixed positive compact harmonic the actual
annular coordinate chart, regular tip, and BF
asymptotic geometry control the true normalized
Robin potential and Gram entries. The input joint
ends and actual finite interior no-degeneracy
are translated literally to the old physical data
rather than to an independent potential family.
The leading spectral Gram is strictly positive
throughout the reference exterior.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
open Set Filter
open scoped Topology

theorem moving_fixed_harmonic_actual_joint_bounds
    {X:Type*} [TopologicalSpace X] {b:X} {P:X→PhysicalWeylProblem} {g lam μ κ a C:ℝ}
    (gp:0<g) (lp:0<lam) (mp:0<μ) (coupling:∀s,(P s).g=g)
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
      (𝓝 b ×ˢ atTop) (𝓝 0))
    (I:∀t>0,ContinuousAt (movingZeroAngleCoordinates P) (b,t))
    (Th:∀t>0,ContinuousAt (movingAngularTheta P μ κ a) (b,t))
    (Ta:∀t>0,ContinuousAt (movingAngularTau P μ κ a) (b,t)):
    MovingRobinJointBounds b P lam μ κ a:=by
  let x:=movingFixedHarmonicCoordinates P lam
  let q:=fun w=>fromCoordinates g lam (x w)
  let r:=movingPhysicalRadius P
  have Q(w:X×ℝ):q w=movingHarmonicData P lam w:=by
    change fromCoordinates g lam (movingFixedHarmonicCoordinates P lam w)=_
    rw [←coupling w.1]
    exact moving_fixed_harmonic_data_readout P lam w
  have nd(t:ℝ)(ht:0<t):Nondegenerate (q (b,t)):=by
    have hr:(P b).R<r (b,t):=by change (P b).R<(P b).R+t;linarith
    have N:=(B b).exterior.chart _ hr
    change Nondegenerate (fromCoordinates (P b).g lam (x (b,t))) at N
    rw [coupling b] at N
    exact N
  obtain ⟨TI,UV0⟩:=moving_fixed_harmonic_joint_end_bounds gp lp mp coupling R Rp Ra cut B tip0 UV C1 F0 M0 P3 P2Q
  change JointPhysicalPotentialEnd _ (fun w=>normalizedGrav (q w))
    (fun w=>robinNormalizedMixed (q w) (r w) (movingAngularTheta P μ κ a w))
    (fun w=>robinNormalizedScalar (q w) (r w) (movingAngularTheta P μ κ a w) (movingAngularTau P μ κ a w))
    (fun w=>gramLeading (q w)) (fun w=>gramMix (q w) (r w)) at TI UV0
  have C0(t:ℝ)(ht:0<t):JointPotentialInterior (b,t)
      (fun w=>normalizedGrav (q w))
      (fun w=>robinNormalizedMixed (q w) (r w) (movingAngularTheta P μ κ a w))
      (fun w=>robinNormalizedScalar (q w) (r w) (movingAngularTheta P μ κ a w) (movingAngularTau P μ κ a w))
      (fun w=>gramLeading (q w)) (fun w=>gramMix (q w) (r w)):=by
    have XC:=moving_fixed_harmonic_joint_interior I lam t ht
    have RC:ContinuousAt r (b,t):=(R.comp continuous_fst.continuousAt).add continuous_snd.continuousAt
    have rp:0<r (b,t):=by change 0<(P b).R+t;linarith
    exact joint_normalized_robin_interior_continuity XC RC (Th t ht) (Ta t ht) (nd t ht) rp.ne'
  have Pos(t:ℝ)(ht:0<t):0<gramLeading (q (b,t)):=
    gramLeading_pos _ (nd t ht).lapse (nd t ht).ell lp
  simp_rw [Q] at TI UV0 C0 Pos
  exact ⟨⟨fun t ht=>(C0 t ht).grav,TI.grav,UV0.grav⟩,
    ⟨fun t ht=>(C0 t ht).mixed,TI.mixed,UV0.mixed⟩,
    ⟨fun t ht=>(C0 t ht).scalar,TI.scalar,UV0.scalar⟩,
    ⟨fun t ht=>(C0 t ht).leading,Pos,TI.gram,UV0.gram⟩,
    ⟨fun t ht=>(C0 t ht).mix,TI.mix,UV0.mix⟩⟩

#print axioms moving_fixed_harmonic_actual_joint_bounds
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
