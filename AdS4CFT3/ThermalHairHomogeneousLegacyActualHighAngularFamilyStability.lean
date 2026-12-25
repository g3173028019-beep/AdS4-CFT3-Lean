import AdS4CFT3.ThermalHairHomogeneousLegacyFamilyUniformHighAngle

/-! # Actual single high-angular stability threshold for original quartic equilibria

Once the actual original continuous weighted branch
has been connected to the true joint regular tip, UV and
annulus, one uniform large-λ threshold follows. The
original physical endpoint records construct the full
WeylBackground for every harmonic. Their actual strong BF
trace supplies the individual force weight decay, so the
verified physical five-cell energy and off-axis exclusion
apply to every sufficiently large compact harmonic of
every nearby genuine quartic equilibrium.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter Set Real Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale Polar.Flux.DynamicChart.UVScale.Angular
open scoped Topology

theorem LegacyQuarticPhysicalEnds.actual_original_force_weight
    {R γ lam μ s h:ℝ} {m χ φ:QBFArealChart→ℝ}
    (E:LegacyQuarticPhysicalEnds R γ lam μ s h m χ φ):
    let P:=legacyQuarticProblem R γ lam μ s h m χ φ
    Tendsto (fun r=>r^(3/8:ℝ)*r*P.b r) atTop (𝓝 0):=by
  let f:=qBFFamilySlice φ s
  obtain ⟨A,_⟩:=strong_BF_amplitude_rates E.scalePos E.valueBF E.normalBF
  have F0:=scaled_decay_unweighted A
  have f0:Tendsto f atTop (𝓝 0):=by
    apply (show Tendsto (fun r=>(r*f r)*r⁻¹) atTop (𝓝 0) by simpa using F0.mul (tendsto_inv_atTop_zero (𝕜:=ℝ))).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    field_simp [rp.ne']
  have B:Tendsto (fun r=> -(9/4)+h*(f r)^2) atTop (𝓝 (-(9/4):ℝ)):=by
    simpa using ((f0.pow 2).const_mul h).const_add (-(9/4):ℝ)
  apply (show Tendsto (fun r=>(r^(3/8:ℝ)*(r*f r))*(-(9/4)+h*(f r)^2)) atTop (𝓝 0) by simpa using A.mul B).congr'
  filter_upwards with r
  change _=r^(3/8:ℝ)*r*qBFQuarticForce h (f r)
  unfold qBFQuarticForce
  ring

theorem original_quartic_neighbor_high_harmonic_no_growth
    {ι:Type*} (K:CompactHarmonicSpectrum ι)
    {R δ:ℝ→ℝ} {b γ lam μ h κ a:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (gp:0<γ) (hp:0≤h) (lp:0<lam) (mp:0<μ) (ap:1<a)
    (cut:∀r≥a,0<robinEll μ κ r)
    (Rc:ContinuousAt R b) (Rb:R b=1)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ s in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom s (δ s))
    (onShell:∀s,QBFArealEquilibria (R s) γ s (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom)
    (physical:∀s l,0<l→LegacyQuarticPhysicalEnds (R s) γ l μ s h m χ φ):
    ∃L:ℝ,0<L∧∀ᶠ s in 𝓝 b,∀i,K.eigenvalue i>L→∀z:ℂ,0<z.re→
      ¬RealRobinMode (legacyQuarticProblem (R s) γ (K.eigenvalue i) μ s h m χ φ) κ z:=by
  let P:=movingLegacyQuartic R γ lam μ h m χ φ
  have Ends:∀ᶠ s in 𝓝 b,OriginalIndividualTipFluxEnd (R s) γ h s m χ φ:=
    Eventually.of_forall fun s=>original_individual_tip_flux_end_from_physical (physical s lam lp)
  obtain ⟨L,Lp,H⟩:=original_quartic_family_uniform_high_angle (lam:=lam) (μ:=μ) (κ:=κ) (a:=a)
    gp hp mp ap cut Rc Rb D E Ends
  have Base:∀s,WeylBackground (P s):=fun s=>(physical s lam lp).actual_original_legacy_WeylBackground (onShell s)
  have BG:∀s i,WeylBackground ((P s).withHarmonic (K.eigenvalue i)):=fun s i=>
    (physical s (K.eigenvalue i) (K.positive i)).actual_original_legacy_WeylBackground (onShell s)
  have dp:∀ᶠ s in 𝓝 b,∀r>(P s).R,0<(P s).d r:=Eventually.of_forall fun s r hr=>Real.exp_pos _
  have mat:=moving_family_angular_positive_actual_matrix Base dp Lp H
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
  exact ⟨L,Lp,actual_family_high_angular_no_growth_from_matrix K P BG mp cut rad bgQ mat⟩

#print axioms original_quartic_neighbor_high_harmonic_no_growth
end AdS4CFT3.Scalar.Thermal.Homogeneous

