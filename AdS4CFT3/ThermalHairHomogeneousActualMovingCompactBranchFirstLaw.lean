import AdS4CFT3.ThermalHairHomogeneousLegacyWeakCompactPhysicalFirstLaw
import AdS4CFT3.ThermalHairHomogeneousLegacyCompactOriginalCanonicalResponse
import AdS4CFT3.ThermalHairHomogeneousLegacyWeakCanonicalBase

/-! # Actual physical first law of the original moving compact quartic branch

All canonical data in the conclusion are constructed from
the very same nonlinear compact family and its genuine
original radial physical endpoint data. Physical ordinary
derivatives are obtained from local Banach first-variation
profiles, moving compact horizon and true renormalized UV
profiles. This result neither presupposes a canonical
response nor assumes joint C² of the nonlinear parameter
family or joint C¹ through the moving areal horizon.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_original_moving_compact_branch_first_law
    {γ lam μ t h:ℝ} {R:ℝ→ℝ} {m χ φ P dm dχ dφ dP:ℝ→ℝ→ℝ}
    (Q:LegacyCompactOnShellFamily γ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h)
      R m χ φ P dm dχ dφ dP)
    {δR:ℝ} (D:HasDerivAt R δR t) (Rp:0<R t)
    (I:LegacyQuarticPhysicalInputs (R t) γ lam μ t h
      (legacyCompactChart R m) (legacyCompactChart R χ) (legacyCompactChart R φ))
    (W:LegacyWeakRegularTangent (R t) t (legacyCompactChart R χ) (legacyCompactChart R φ))
    {b:ℝ} (B:R t<b) (QH:PhysicalMovingProfilePath t)
    (zeroH:∀ᶠ s in 𝓝 t,QH.path s physicalCompactHorizon=0)
    (Hrepr:∀r∈Ioo (R t) b,∀ᶠ s in 𝓝 t,(qBFMetricBlack (legacyCompactChart R m) s r:ℂ)=
      QH.path s (movingPhysicalCompactCoordinate R s r))
    {α:ℝ→ℝ} {δα:ℝ} (Dα:HasDerivAt α δα t)
    (QE BV NV:PhysicalMovingProfilePath t)
    (zeroN:∀ᶠ s in 𝓝 t,NV.terminal s=0)
    (E:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,
      legacyOriginalComplexEnergyCutoff μ γ (legacyCompactChart R m) (legacyCompactChart R φ) s r=
        QE.path s (movingPhysicalCompactCoordinate R s r))
    (Xeq:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,
      legacyOriginalBFValue (legacyCompactChart R φ) s r=
        (α s:ℂ)*dynBFLog μ r+BV.path s (movingPhysicalCompactCoordinate R s r))
    (Neq:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,
      dynBFLog μ r*(legacyWeakBFNormal (legacyCompactChart R φ) s r-(α s:ℂ))=
        NV.path s (movingPhysicalCompactCoordinate R s r))
    {vol G κ:ℝ} (GN:G≠0):
    ∃C:LegacyQuarticCanonicalResponse I,
      let Ephys:=physicalNonlinearMixedEnergy γ vol G κ QE.terminal α
      Ephys t=(γ*staticThermalEnergyScale vol G)*(I.energy+κ*I.α^2/2)∧
      HasDerivAt Ephys
        (staticHawkingTemperature C.J.k*staticHorizonEntropyDerivative vol G (R t) δR+
          (γ*staticThermalEnergyScale vol G)*(κ*I.α-I.β)*δα) t∧
      HasDerivAt (physicalAreaEntropy vol G R) (staticHorizonEntropyDerivative vol G (R t) δR) t∧
      (δα:ℂ)=C.staticMetric.boundary.alpha W.a (C.J.k*R t*δR/2:ℝ)∧
      HasDerivAt BV.terminal (C.staticMetric.boundary.beta W.a (C.J.k*R t*δR/2:ℝ)) t:=by
  have A:=Q.actual_weak_areal_equilibria D Rp
  obtain ⟨C⟩:=A.actual_weak_canonical_response_exists I
  obtain ⟨E0,ED,SD,J,J0,αD,βD⟩:=C.actual_compact_weak_original_physical_first_law A W
    rfl D B QH zeroH Hrepr Dα QE BV NV zeroN E Xeq Neq (vol:=vol) (κ:=κ) GN
  rw [J0] at αD βD
  exact ⟨C,E0,ED,SD,αD,βD⟩

#print axioms actual_original_moving_compact_branch_first_law
end AdS4CFT3.Scalar.Thermal.Homogeneous
