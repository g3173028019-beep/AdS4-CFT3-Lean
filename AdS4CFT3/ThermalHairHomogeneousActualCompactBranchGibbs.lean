import AdS4CFT3.ThermalHairHomogeneousCompactLapseProfile
import AdS4CFT3.ThermalHairHomogeneousCompactBlackeningProfileConstruction
import AdS4CFT3.ThermalHairHomogeneousLegacyWeakCompactGibbs
import AdS4CFT3.ThermalHairHomogeneousLegacyCompactNearRadial
import AdS4CFT3.ThermalHairHomogeneousLegacyWeakCanonicalBase

/-! # Actual original moving compact nonlinear branch: constructed temperature and Gibbs response

The canonical response, physical blackening horizon profile
and physical Hawking gravity profile are all constructed
from the same original nonlinear compact Einstein--KG family.
The near-horizon input consists of the genuine original
mass, compact mass normal and χ profile first jets plus the
literal moving horizon mass relation. The true D=exp(−χ)
profile and K=DF_r profile follow by Banach profile calculus.
The true ordinary source derivatives and Gibbs law follow
with the actual moving UV BF and energy profiles. There
is no independent canonical response, no independently
postulated K profile and no joint C² interior or C¹
moving areal horizon extension.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_original_compact_branch_Gibbs_law
    {γ lam μ t h:ℝ} {R:ℝ→ℝ} {m χ φ P dm dχ dφ dP:ℝ→ℝ→ℝ}
    (Q:LegacyCompactOnShellFamily γ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h)
      R m χ φ P dm dχ dφ dP)
    {δR:ℝ} (DR:HasDerivAt R δR t) (Rp:0<R t)
    (I:LegacyQuarticPhysicalInputs (R t) γ lam μ t h
      (legacyCompactChart R m) (legacyCompactChart R χ) (legacyCompactChart R φ))
    (W:LegacyWeakRegularTangent (R t) t (legacyCompactChart R χ) (legacyCompactChart R φ))
    (M:CompactHorizonBandProfile t m) (M₁:CompactHorizonBandProfile t dm) (Χ:CompactHorizonBandProfile t χ)
    (massH:∀ᶠ s in 𝓝 t,m s 1=R s*((R s)^2-1)/2)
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
    ∃QH:LocalMovingHorizonProfile t R (fun s r=>(qBFMetricBlack (legacyCompactChart R m) s r:ℂ)),
    ∃QK:LocalMovingHorizonProfile t R
      (fun s r=>(legacyOriginalGravity (legacyCompactChart R m) (legacyCompactChart R χ) s r:ℂ)),
      let N:=γ*staticThermalEnergyScale vol G
      let T:=compactHorizonHawkingTemperature QK
      let j:=legacyWeakCompactMixedSourcePath κ α BV
      let J:=C.J.k*R t*δR/2
      let dT:=(C.staticMetric.temperature C.J.k I.H.dH (γ*R t*I.H.pH^2) I.H.pH W.a J).re
      let dj:=(C.staticMetric.boundary.source κ W.a J).re
      QH.path=compactBlackeningProfilePath R M.path∧
      QK.path=compactGravityProfilePath R M.path M₁.path (compactLapsePath Χ.path)∧
      (∀ᶠ s in 𝓝 t,QH.terminal s=0)∧
      T t=staticHawkingTemperature C.J.k∧j t=κ*I.α-I.β∧
      (δα:ℂ)=C.staticMetric.boundary.alpha W.a J∧
      HasDerivAt T dT t∧HasDerivAt j dj t∧
      HasDerivAt (physicalMixedGibbsEnergy N (physicalNonlinearMixedEnergy γ vol G κ QE.terminal α)
          T (physicalAreaEntropy vol G R) j α)
        (-(vol*(R t)^2/(4*G))*dT-N*I.α*dj) t:=by
  have A:=Q.actual_weak_areal_equilibria DR Rp
  obtain ⟨C⟩:=A.actual_weak_canonical_response_exists I
  obtain ⟨D,D0⟩:=Χ.actual_lapse_profile
  obtain ⟨QK,K0⟩:=actual_compact_original_gravity_profile_exists Q DR Rp C M M₁ D
  obtain ⟨QH,H0,zeroH⟩:=actual_compact_original_blackening_profile_exists Q DR Rp M massH
  rw [D0] at K0
  have near:=Q.nearby_areal_mass_differentiability DR.continuousAt Rp
  obtain ⟨a0,a1,T0,j0,T1,j1⟩:=C.actual_weak_compact_nonlinear_source_path_jet A W
    rfl DR QH zeroH QK near Dα BV NV zeroN Xeq Neq κ
  have G0:=C.actual_weak_compact_nonlinear_Gibbs_first_law A W rfl DR QH zeroH QK near
    Dα QE BV NV zeroN E Xeq Neq (vol:=vol) (κ:=κ) GN
  exact ⟨C,QH,QK,H0,K0,zeroH,T0,j0,a1,T1,j1,G0⟩

#print axioms actual_original_compact_branch_Gibbs_law
end AdS4CFT3.Scalar.Thermal.Homogeneous
