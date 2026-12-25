import AdS4CFT3.ThermalHairHomogeneousLegacyCanonicalSeedActualRows
import AdS4CFT3.ThermalHairHomogeneousLegacyMovingExteriorChart
import AdS4CFT3.ThermalHairPolarActualZeroFrequencyExterior

/-! # The true original joint polynomialized source at zero is an actual static normalized solution

For the same original canonical normalized SeedODE
at z=0, use the actual nonlinear quartic constraint
geometry and direct original undivided static rows.
The literal stationary normalization has exp(0)=1.
Its true moving-radius matched exterior is the same
ordinary real polynomial ray used to construct the
joint source determinant. It admits a global
four-field original static solution with zero raw
stationary shift and true horizon normalization.
This addresses the static physical problem separately
from the nonzero-frequency OnShell record.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Complex
open Polar.Frequency Polar.FiniteTransfer Polar.Flux Polar.Flux.Window Polar.StaticCore
open Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale Polar.Flux.DynamicChart.StaticFrequency
open scoped Topology

set_option maxHeartbeats 500000 in
theorem actual_original_moving_static_seed_global
    {R k d₀ p₀ p₁ l B₀ U₀:ℝ→ℝ} {γ lam μ h a t e:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (T:OriginalHorizonLimits R k d₀ p₀ p₁ l B₀ U₀ m χ φ h t)
    (K:OriginalMetricSlab R k m χ a t)
    (A:QBFArealEquilibria (R t) γ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom)
    (Fpos:∀r>R t,0<qBFMetricBlack m t r) (lp:0<lam)
    {C V:ℂ} {U:Seed (R t) (R t+a)}
    (H:OriginalMovingRealExterior R γ lam μ h e m χ φ t)
    (ep:0<e) (ea:e<a)
    (SeedRows:SeedODE K.interval (canonicalSlab T K)
      (qBFMetricLapse χ t) (legacyArealSpeed (qBFMetricLapse χ t) (qBFMetricBlack m t)) (k t) γ lam 0 C V U):
    let P:=legacyQuarticProblem (R t) γ lam μ t h m χ φ
    let u:=fun r:ℝ=>Polar.Flux.stationary r (P.s r) 0 1 (advancedAt U (projIcc (R t) (R t+a) K.interval.le r))
    let v:=Polar.Flux.stationary (R t+e:ℝ) (P.s (R t+e)) 0 1
      (advancedAt U ⟨R t+e,⟨by linarith,by linarith⟩⟩)
    let w:=fun r:ℝ=>if r≤R t+e then u r else H.chart.solution γ lam 0 v r
    (∀r>R t,HasDerivAt w
      (polynomialVelocity r (P.d r) (P.s r) (P.Z r) (P.p r) (P.b r) (P.M r) γ lam 0 (w r)) r)∧
    (∀r>R t,w r 1=0)∧
    (∀r>R t,Polar.StaticCore.Jets r (fun x=>staticProject (w x))
      (Polar.StaticCore.evolution r (P.d r) (P.s r) (P.Z r) (P.p r) (P.b r) (P.M r) γ lam (staticProject (w r)))):=by
  let P:=legacyQuarticProblem (R t) γ lam μ t h m χ φ
  let r0:=R t+e
  have er:r0∈Ioo (R t) (R t+a):=⟨by dsimp [r0];linarith,by dsimp [r0];linarith⟩
  let v:=Polar.Flux.stationary r0 (P.s r0) 0 1 (advancedAt U ⟨r0,Ioo_subset_Icc_self er⟩)
  let u:=fun r:ℝ=>Polar.Flux.stationary r (P.s r) 0 1 (advancedAt U (projIcc (R t) (R t+a) K.interval.le r))
  have Geo:ConstraintGeometry P.R (realLift P.d) (realLift P.s) (realLift P.Z)
      (realLift P.p) (realLift P.b) (realLift P.M) P.g:=
    legacy_actual_Weyl_background_constraint_geometry A Fpos lam μ
  have rows:=actual_canonical_zero_seed_physical_rows T Geo K lp SeedRows
  have J(r:ℝ)(hr:r∈Ioo (R t) (R t+a)):HasDerivAt u
      (polynomialVelocity r (P.d r) (P.s r) (P.Z r) (P.p r) (P.b r) (P.M r) γ lam 0 (u r)) r:=(rows r hr).1
  have O(r:ℝ)(hr:r∈Ioo (R t) (R t+a)):u r 1=0:=(rows r hr).2
  have F:=actual_real_zero_static_global_glue H er.1 er.2 J O
  have eq:u r0=v:=by dsimp [u,v];rw [projIcc_of_mem _ (Ioo_subset_Icc_self er)]
  dsimp only at F ⊢
  rw [eq] at F
  exact F

#print axioms actual_original_moving_static_seed_global
end AdS4CFT3.Scalar.Thermal.Homogeneous
