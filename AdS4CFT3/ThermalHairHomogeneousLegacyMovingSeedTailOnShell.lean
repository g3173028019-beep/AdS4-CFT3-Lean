import AdS4CFT3.ThermalHairHomogeneousLegacyCanonicalSeedActualRows
import AdS4CFT3.ThermalHairHomogeneousLegacyMovingExteriorChart
import AdS4CFT3.ThermalHairHomogeneousLegacyJointStationaryCauchy
import AdS4CFT3.ThermalHairPolarDynamicActualPolynomialRay

/-! # The normalized true original moving incoming seed yields actual OnShell on the exterior ray

The original real canonical seed has exact physical five
stationary equations and zero mixed/diagonal constraint
at every interior point. Select the actual moving
ordinary matching radius. Its physical phase is fixed by
the original optical primitive. The old polynomial ray's
true homogeneous constraint transport then establishes
the full original dynamical equations on that exterior,
without assuming the constraint for all radial points.
The static sector is explicitly excluded from the
nonzero-frequency reduction.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Complex
open Polar.Frequency Polar.FiniteTransfer Polar.Flux Polar.Flux.Window
open Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale Polar.Flux.DynamicChart.StaticFrequency
open scoped Topology

set_option maxHeartbeats 450000 in
theorem actual_original_moving_seed_tail_onShell
    {R k d₀ p₀ p₁ l B₀ U₀:ℝ→ℝ} {γ lam μ h a t e:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (T:OriginalHorizonLimits R k d₀ p₀ p₁ l B₀ U₀ m χ φ h t)
    (K:OriginalMetricSlab R k m χ a t)
    (A:QBFArealEquilibria (R t) γ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom)
    (Fpos:∀r>R t,0<qBFMetricBlack m t r)
    (τ:ℝ→ℝ) (clock:∀r>R t,HasDerivAt τ (1/legacyArealSpeed (qBFMetricLapse χ t) (qBFMetricBlack m t) r) r)
    (gp:0≤γ) (lp:0<lam) {z C V:ℂ} (zp:0≤z.re) (zn:z≠0)
    {U:Seed (R t) (R t+a)}
    (H:OriginalMovingRealExterior R γ lam μ h e m χ φ t)
    (ep:0<e) (ea:e<a)
    (SeedRows:SeedODE K.interval (canonicalSlab T K)
      (qBFMetricLapse χ t) (legacyArealSpeed (qBFMetricLapse χ t) (qBFMetricBlack m t)) (k t) γ lam z C V U):
    let P:=legacyQuarticProblem (R t) γ lam μ t h m χ φ
    let v:=stationary (R t+e:ℝ) (P.s (R t+e)) z (Complex.exp (z*(τ (R t+e):ℂ)))
      (advancedAt U ⟨R t+e,⟨by linarith,by linarith⟩⟩)
    OnShell (R t+e) (realLift P.d) (realLift P.s) (realLift P.Z)
      (realLift P.p) (realLift P.b) (realLift P.M) γ lam z (H.chart.solution γ lam z v):=by
  let P:=legacyQuarticProblem (R t) γ lam μ t h m χ φ
  let r:=R t+e
  have er:r∈Ioo (R t) (R t+a):=⟨by dsimp [r];linarith,by dsimp [r];linarith⟩
  let q:=advancedAt U ⟨r,Ioo_subset_Icc_self er⟩
  let v:=stationary r (P.s r) z (Complex.exp (z*(τ r:ℂ))) q
  have Geo:ConstraintGeometry P.R (realLift P.d) (realLift P.s) (realLift P.Z)
      (realLift P.p) (realLift P.b) (realLift P.M) P.g:=
    legacy_actual_Weyl_background_constraint_geometry A Fpos lam μ
  have J:=actual_original_canonical_seed_physical_rows (μ:=μ) T K A Fpos τ clock gp lp zp zn SeedRows r er
  have D:Polar.Flux.diagonal r (P.d r) (P.s r) (P.Z r) (P.p r) (P.b r) γ lam z v=0:=by
    simpa only [v,q,projIcc_of_mem _ (Ioo_subset_Icc_self er)] using J.2.1
  obtain ⟨_,Zpos,_⟩:=true_exterior_enthalpy_redshift_positive T Geo
  have Rn:∀u>R t,P.Z u≠0:=fun u hu=>(Zpos u hu).ne'
  exact RealExterior.actual_onShell_from_constrained_center H Geo er.1 Rn zn v D

#print axioms actual_original_moving_seed_tail_onShell
end AdS4CFT3.Scalar.Thermal.Homogeneous
