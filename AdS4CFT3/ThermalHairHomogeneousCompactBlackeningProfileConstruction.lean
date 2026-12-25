import AdS4CFT3.ThermalHairHomogeneousCompactGravityProfileConstruction
import AdS4CFT3.ThermalHairHomogeneousCompactBlackeningProfileAlgebra
import AdS4CFT3.ThermalHairHomogeneousLegacyWeakBlackeningMixedJet

/-! # The actual compact blackening horizon profile is constructed from original mass

The genuine compact near-horizon mass and its ordinary
parameter first jet give the actual blackening profile.
The true original nonlinear horizon mass relation
m(s,1)=R(s)(R(s)²−1)/2 makes its physical compact
terminal zero for nearby parameters. A mere fixed-radius
germ is not used: the profile represents the literal
blackening on the entire moving exterior neighborhood.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_compact_original_blackening_profile_exists
    {γ t:ℝ} {V v1 v2:ℝ→ℝ} {R:ℝ→ℝ} {m χ φ P dm dχ dφ dP:ℝ→ℝ→ℝ}
    (Q:LegacyCompactOnShellFamily γ t V v1 v2 R m χ φ P dm dχ dφ dP)
    {δR:ℝ} (DR:HasDerivAt R δR t) (Rp:0<R t)
    (M:CompactHorizonBandProfile t m)
    (massH:∀ᶠ s in 𝓝 t,m s 1=R s*((R s)^2-1)/2):
    ∃B:LocalMovingHorizonProfile t R (fun s r=>(qBFMetricBlack (legacyCompactChart R m) s r:ℂ)),
      B.path=compactBlackeningProfilePath R M.path∧
      (∀ᶠ s in 𝓝 t,B.terminal s=0):=by
  let K:=compactBlackeningProfilePath R M.path
  let F:=fun s r=>(qBFMetricBlack (legacyCompactChart R m) s r:ℂ)
  have KD:DifferentiableAt ℝ K t:=compactBlackeningProfilePath_differentiable DR Rp M.parameter.differentiableAt
  have B:R t<3*R t/2:=by linarith
  have H:∀ᶠ s in 𝓝 t,∀r∈Ioo (R s) (3*R t/2),
      F s r=K s (movingPhysicalCompactCoordinate R s r):=by
    filter_upwards [moving_areal_horizon_band DR.continuousAt Rp,M.represents] with s HS HM
    intro r hr
    let u:=physicalArealCompactCoordinate (R s) r
    have U:=HS.2 r hr
    have rr:=HS.1.trans hr.1
    have sqrtu:Real.sqrt u=R s/r:=Real.sqrt_sq (div_nonneg HS.1.le rr.le)
    change (qBFMetricBlack (legacyCompactChart R m) s r:ℂ)=K s (clampedPhysicalCompactCoordinate u)
    unfold K
    rw [compactBlackeningProfilePath_apply _ _ _ U,HM u U,sqrtu]
    unfold qBFMetricBlack legacyCompactChart legacyCompactArealPull
    dsimp only
    unfold u physicalArealCompactCoordinate
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr HS.1.ne',Complex.ofReal_ne_zero.mpr rr.ne'] <;> ring
  have A:=Q.actual_weak_areal_equilibria DR Rp
  have Fd:∀r>R t,DifferentiableAt ℝ (F t) r:=by
    intro r hr
    exact (legacy_weak_blackening_radial_formula (Rp.trans hr).ne'
      (A.massJet.fixed_radial_jet hr)).ofReal_comp.differentiableAt
  obtain ⟨L,e,_⟩:=localMovingHorizonProfile_of_areal Rp B KD.hasDerivAt H Fd
  refine ⟨L,e,?_⟩
  filter_upwards [M.represents,massH,DR.continuousAt.eventually (Ioi_mem_nhds Rp)] with s MS MH RS
  unfold LocalMovingHorizonProfile.terminal
  rw [e]
  apply compactBlackeningProfilePath_horizon_zero _ _ _ RS
  unfold physicalCompactHorizon
  rw [MS 1 (by norm_num),MH]

#print axioms actual_compact_original_blackening_profile_exists
end AdS4CFT3.Scalar.Thermal.Homogeneous
