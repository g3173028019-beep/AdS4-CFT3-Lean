import AdS4CFT3.ThermalHairHomogeneousOriginalCurveBaseUniqueness
import AdS4CFT3.ThermalHairHomogeneousEqualPhysicalCurveObservation

/-! # Align two actual nonlinear curves at the same original saddle

The two actual raw compact branch constructions may choose
independent canonical static metric bases. The exact equality
of original radial base slices fixes the same physical horizon
controls, observables and unique response matrix. Transport the
second actual curve to the first canonical chart without changing
its path functions, derivatives or tangent direction. Thus the
genuine chart observation supporting the physical local inverse,
Gibbs Hessian and energy minimum has no additional common-matrix
assumption.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem genuine_chart_observation_from_same_original_saddle
    {R γ lam μ t₁ t₂ h:ℝ} {m₁ χ₁ φ₁ m₂ χ₂ φ₂:QBFArealChart→ℝ}
    {I₁:LegacyQuarticPhysicalInputs R γ lam μ t₁ h m₁ χ₁ φ₁}
    {I₂:LegacyQuarticPhysicalInputs R γ lam μ t₂ h m₂ χ₂ φ₂}
    (C₁:LegacyQuarticCanonicalResponse I₁) (C₂:LegacyQuarticCanonicalResponse I₂)
    (M:qBFFamilySlice m₁ t₁=qBFFamilySlice m₂ t₂)
    (Χ:qBFFamilySlice χ₁ t₁=qBFFamilySlice χ₂ t₂)
    (Φ:qBFFamilySlice φ₁ t₁=qBFFamilySlice φ₂ t₂)
    (κ vol G:ℝ)
    (U₁:PhysicalHorizonResponseCurve
      (C₁.staticMetric.realStateResponse C₁.J.k I₁.H.dH (γ*R*I₁.H.pH^2) I₁.H.pH κ vol G)
      I₁.H.pH (C₁.J.k*R/2) (I₁.H.φH,R) (vol*R^2/(4*G),I₁.α))
    (U₂:PhysicalHorizonResponseCurve
      (C₂.staticMetric.realStateResponse C₂.J.k I₂.H.dH (γ*R*I₂.H.pH^2) I₂.H.pH κ vol G)
      I₂.H.pH (C₂.J.k*R/2) (I₂.H.φH,R) (vol*R^2/(4*G),I₂.α))
    {F S:(ℝ×ℝ)→(ℝ×ℝ)} {Gibbs:(ℝ×ℝ)→ℝ}
    (stateBase:S (I₁.H.φH,R)=(vol*R^2/(4*G),I₁.α))
    (ind:U₁.tangent.1*U₂.tangent.2-U₁.tangent.2*U₂.tangent.1≠0)
    (AF:∀ᶠ s in 𝓝 U₁.t,U₁.source s=F (U₁.horizon s))
    (BF:∀ᶠ s in 𝓝 U₂.t,U₂.source s=F (U₂.horizon s))
    (AS:∀ᶠ s in 𝓝 U₁.t,U₁.state s=S (U₁.horizon s))
    (BS:∀ᶠ s in 𝓝 U₂.t,U₂.state s=S (U₂.horizon s))
    (AG:∀ᶠ s in 𝓝 U₁.t,U₁.gibbs s=Gibbs (U₁.horizon s))
    (BG:∀ᶠ s in 𝓝 U₂.t,U₂.gibbs s=Gibbs (U₂.horizon s)):
    ∃O:GenuineHorizonChartObservation (γ*staticThermalEnergyScale vol G) F S Gibbs (I₁.H.φH,R),
      O.response=C₁.staticMetric.realStateResponse C₁.J.k I₁.H.dH (γ*R*I₁.H.pH^2) I₁.H.pH κ vol G∧
      O.p=I₁.H.pH∧O.u=C₁.J.k*R/2∧O.A.tangent=U₁.tangent∧O.B.tangent=U₂.tangent:=by
  obtain ⟨k,p,φ,a,_,_,J⟩:=actual_original_curves_same_saddle_response C₁ C₂ M Χ Φ κ vol G
  have xeq:(I₁.H.φH,R)=(I₂.H.φH,R):=Prod.ext φ rfl
  have seq:S (I₁.H.φH,R)=(vol*R^2/(4*G),I₂.α):=stateBase.trans (Prod.ext rfl a)
  have ueq:C₁.J.k*R/2=C₂.J.k*R/2:=by rw [k]
  exact genuine_chart_observation_from_equal_curves U₁ U₂ J p ueq xeq seq stateBase rfl ind AF BF AS BS AG BG

#print axioms genuine_chart_observation_from_same_original_saddle
end AdS4CFT3.Scalar.Thermal.Homogeneous
