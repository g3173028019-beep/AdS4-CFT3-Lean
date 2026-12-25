import AdS4CFT3.ThermalHairHomogeneousLegacyCanonicalSeedActualRows
import AdS4CFT3.ThermalHairHomogeneousLegacyMovingExteriorChart
import AdS4CFT3.ThermalHairPolarDynamicActualPhysicalRayGluing

/-! # Actual original complete global normalized nonzero-frequency field

The real original canonical moving seed supplies the
genuine local stationary equations. Use the archived
true polynomial overlap uniqueness and exact constraint
propagation to obtain one original OnShell field on
the whole ordinary exterior, matching the normalized
advanced data all the way to the horizon and the
exact same moving real ray used in the joint
source theorem. In particular the two physical source
columns are not merely solutions on the far exterior.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Complex
open Polar.Frequency Polar.FiniteTransfer Polar.Flux Polar.Flux.Window
open Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale Polar.Flux.DynamicChart.StaticFrequency
open scoped Topology

set_option maxHeartbeats 500000 in
theorem actual_original_moving_seed_global_onShell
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
    let u:=fun r:ℝ=>stationary r (P.s r) z (Complex.exp (z*(τ r:ℂ))) (advancedAt U (projIcc (R t) (R t+a) K.interval.le r))
    let v:=stationary (R t+e:ℝ) (P.s (R t+e)) z (Complex.exp (z*(τ (R t+e):ℂ)))
      (advancedAt U ⟨R t+e,⟨by linarith,by linarith⟩⟩)
    let w:=fun r:ℝ=>if r≤R t+e then u r else H.chart.solution γ lam z v r
    OnShell (R t) (realLift P.d) (realLift P.s) (realLift P.Z)
      (realLift P.p) (realLift P.b) (realLift P.M) γ lam z w∧
    (∀r≤R t+e,w r=u r)∧(∀r>R t+e,w r=H.chart.solution γ lam z v r):=by
  let P:=legacyQuarticProblem (R t) γ lam μ t h m χ φ
  let r0:=R t+e
  have er:r0∈Ioo (R t) (R t+a):=⟨by dsimp [r0];linarith,by dsimp [r0];linarith⟩
  let v:=stationary r0 (P.s r0) z (Complex.exp (z*(τ r0:ℂ)))
    (advancedAt U ⟨r0,Ioo_subset_Icc_self er⟩)
  let u:=fun r:ℝ=>stationary r (P.s r) z (Complex.exp (z*(τ r:ℂ))) (advancedAt U (projIcc (R t) (R t+a) K.interval.le r))
  have Geo:ConstraintGeometry P.R (realLift P.d) (realLift P.s) (realLift P.Z)
      (realLift P.p) (realLift P.b) (realLift P.M) P.g:=
    legacy_actual_Weyl_background_constraint_geometry A Fpos lam μ
  obtain ⟨_,Zpos,_⟩:=true_exterior_enthalpy_redshift_positive T Geo
  have Rn:∀r>R t,P.Z r≠0:=fun r hr=>(Zpos r hr).ne'
  have rows:=actual_original_canonical_seed_physical_rows (μ:=μ) T K A Fpos τ clock gp lp zp zn SeedRows
  have J(r:ℝ)(hr:r∈Ioo (R t) (R t+a)):HasDerivAt u
      (Polar.Flux.velocity r (P.d r) (P.s r) (P.Z r) (P.p r) (P.b r) (P.M r) γ lam z (u r)) r:=(rows r hr).1
  have C0(r:ℝ)(hr:r∈Ioo (R t) (R t+a)):Polar.Flux.diagonal r (P.d r) (P.s r) (P.Z r) (P.p r) (P.b r) γ lam z (u r)=0:=(rows r hr).2.1
  have F:=H.glue_actual_original_field Geo er.1 er.2 Rn zn J C0
  have eq:u r0=v:=by dsimp [u,v];rw [projIcc_of_mem _ (Ioo_subset_Icc_self er)]
  dsimp only at F ⊢
  rw [eq] at F
  exact F

#print axioms actual_original_moving_seed_global_onShell
end AdS4CFT3.Scalar.Thermal.Homogeneous
