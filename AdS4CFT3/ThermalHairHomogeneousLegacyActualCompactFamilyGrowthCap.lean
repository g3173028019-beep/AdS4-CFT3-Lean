import AdS4CFT3.ThermalHairHomogeneousLegacyJointFixedHarmonicPotentialBounds
import AdS4CFT3.ThermalHairPolarDynamicActualFamilyUniformGrowthCap

/-! # Original genuine nearby compact Einstein--KG growth band

The actual original quartic weighted family has one
uniform high-angular physical exclusion. For every
remaining fixed positive compact harmonic its true
joint geometric rates also supply a uniform normalized
coupled Robin potential lower comparison. Finiteness
of the compact Laplace sublevel then produces one
finite real growth-frequency bound for every nearby
physical background. The real-axis restriction is
the original coupled complex flux exclusion, not
an additional fixed-frequency hypothesis.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale Polar.Flux.DynamicChart.UVScale.Angular
open scoped Topology

set_option maxHeartbeats 450000 in
theorem original_quartic_actual_compact_family_growth_cap
    {ι:Type*} (K:CompactHarmonicSpectrum ι)
    {R δ:ℝ→ℝ} {b γ lam μ h κ a:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (gp:0<γ) (hp:0≤h) (lp:0<lam) (mp:0<μ) (ap:1<a)
    (cut:∀r≥a,0<robinEll μ κ r)
    (Rc:ContinuousAt R b) (Rb:R b=1)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ s in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom s (δ s))
    (onShell:∀s,QBFArealEquilibria (R s) γ s (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom)
    (physical:∀s l,0<l→LegacyQuarticPhysicalEnds (R s) γ l μ s h m χ φ):
    ∃L Q:ℝ,0<L∧0≤Q∧∀ᶠ s in 𝓝 b,∀(i:ι) (z:ℂ),0<z.re→
      RealRobinMode (legacyQuarticProblem (R s) γ (K.eigenvalue i) μ s h m χ φ) κ z→
        K.eigenvalue i≤L∧z.im=0∧z.re≤Q:=by
  let P:=movingLegacyQuartic R γ lam μ h m χ φ
  have BG(s:ℝ)(i:ι):WeylBackground ((P s).withHarmonic (K.eigenvalue i)):=
    (physical s (K.eigenvalue i) (K.positive i)).actual_original_legacy_WeylBackground (onShell s)
  obtain ⟨L,Lp,high⟩:=original_quartic_neighbor_high_harmonic_no_growth (lam:=lam) K gp hp lp mp ap cut Rc Rb D E onShell physical
  have rad:∀ᶠ s in 𝓝 b,(P s).R<a∧(P s).mu=μ:=by
    have Rba:R b<a:=by rw [Rb];exact ap
    exact (Rc.eventually (Iio_mem_nhds Rba)).mono fun s h=>⟨h,rfl⟩
  have bgQ:∀s i,Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates (P s).d (P s).s (P s).Z
      (P s).p (P s).b (P s).M (P s).g (K.eigenvalue i) r 4)) atTop (𝓝 0):=by
    intro s i
    have H:=(physical s (K.eigenvalue i) (K.positive i)).actual_original_force_weight
    apply H.congr'
    exact Eventually.of_forall fun r=>by
      change r^(3/8:ℝ)*r*qBFQuarticForce h (φ (s,r))=r^(3/8:ℝ)*(r*qBFQuarticForce h (φ (s,r)))
      ring
  have J:∀i,K.eigenvalue i≤L→MovingRobinJointBounds b P (K.eigenvalue i) μ κ a:=by
    intro i hi
    have U:=original_quartic_moving_fixed_harmonic_joint_bounds gp hp (K.positive i) mp ap cut Rc Rb D E onShell
      (fun s=>physical s (K.eigenvalue i) (K.positive i))
    exact ⟨U.grav,U.mixed,U.scalar,U.leading,U.mix⟩
  obtain ⟨Q,Qp,G⟩:=actual_compact_family_joint_growth_cap K P BG gp mp (Eventually.of_forall fun _=>rfl) rad cut bgQ high J
  refine ⟨L,Q,Lp,Qp,G.mono fun s g i z zp m=>?_⟩
  obtain ⟨ang,rate⟩:=g i z zp m
  exact ⟨ang,(BG s i).full_growth_real zp m,rate⟩

#print axioms original_quartic_actual_compact_family_growth_cap
end AdS4CFT3.Scalar.Thermal.Homogeneous
