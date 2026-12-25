import AdS4CFT3.ThermalHairHomogeneousLegacyMovingMatterSlabComponent
import AdS4CFT3.ThermalHairHomogeneousLegacyMovingMetricSlabComponent
import AdS4CFT3.ThermalHairHomogeneousLegacyQuarticPhysicalBackground
import AdS4CFT3.ThermalHairPolarDynamicActualSeedPhysicalRows

/-! # The true original physical normalized seed is a complete nonzero-frequency wave

The original jointly constructed moving SeedODE may
be used on any genuine canonical slab, without
introducing a second fixed-background analytic Germ.
Its actual old matter constraint and complete five
stationary original rows follow from the same
nonlinear quartic background. No frequency division
is applied to the static sector here.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Complex
open Polar.Frequency Polar.FiniteTransfer Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Flux.DynamicChart.StaticFrequency
open scoped Topology

theorem local_restrict_chart_self {R t:ℝ} (H:MatterChart (Icc R t)):
    restrictChart (le_refl t) H=H:=by
  cases H
  rfl

set_option maxHeartbeats 500000 in
theorem actual_original_canonical_seed_physical_rows
    {R k d₀ p₀ p₁ l B₀ U₀:ℝ→ℝ} {γ lam μ h a s:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (H:OriginalHorizonLimits R k d₀ p₀ p₁ l B₀ U₀ m χ φ h s)
    (K:OriginalMetricSlab R k m χ a s)
    (A:QBFArealEquilibria (R s) γ s (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom)
    (Fpos:∀r>R s,0<qBFMetricBlack m s r)
    (τ:ℝ→ℝ) (clock:∀r>R s,HasDerivAt τ (1/legacyArealSpeed (qBFMetricLapse χ s) (qBFMetricBlack m s) r) r)
    (gp:0≤γ) (lp:0<lam) {z C V:ℂ} (zp:0≤z.re) (zn:z≠0)
    {U:Seed (R s) (R s+a)}
    (SeedRows:SeedODE K.interval (canonicalSlab H K)
      (qBFMetricLapse χ s) (legacyArealSpeed (qBFMetricLapse χ s) (qBFMetricBlack m s)) (k s) γ lam z C V U):
    let P:=legacyQuarticProblem (R s) γ lam μ s h m χ φ
    let u:=fun r:ℝ=>advancedAt U (projIcc (R s) (R s+a) K.interval.le r)
    let w:=fun r:ℝ=>Polar.Flux.stationary r (P.s r) z (Complex.exp (z*(τ r:ℂ))) (u r)
    ∀r∈Ioo (R s) (R s+a),
      HasDerivAt w (Polar.Flux.velocity r (P.d r) (P.s r) (P.Z r) (P.p r) (P.b r) (P.M r) γ lam z (w r)) r ∧
      Polar.Flux.diagonal r (P.d r) (P.s r) (P.Z r) (P.p r) (P.b r) γ lam z (w r)=0∧
      Polar.Flux.offSlope r (P.d r) (P.s r) (P.Z r) (P.p r) γ lam z (w r)=
        Polar.Flux.sizeNormal (P.s r) z (Complex.exp (z*(τ r:ℂ))) (u r):=by
  let P:=legacyQuarticProblem (R s) γ lam μ s h m χ φ
  have Geo:ConstraintGeometry P.R (realLift P.d) (realLift P.s) (realLift P.Z)
      (realLift P.p) (realLift P.b) (realLift P.M) P.g:=
    legacy_actual_Weyl_background_constraint_geometry A Fpos lam μ
  have S0:SeedODE K.interval (restrictChart (le_refl (R s+a)) (canonicalSlab H K))
      P.d P.s (k s) γ lam z C V U:=by rw [local_restrict_chart_self];exact SeedRows
  exact actual_closed_seed_complete_original_rows_on_slab H Geo clock gp lp K K.interval (le_refl _) zp zn S0

#print axioms actual_original_canonical_seed_physical_rows
end AdS4CFT3.Scalar.Thermal.Homogeneous
