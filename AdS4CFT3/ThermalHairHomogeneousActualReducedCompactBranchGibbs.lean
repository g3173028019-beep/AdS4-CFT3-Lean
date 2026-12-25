import AdS4CFT3.ThermalHairHomogeneousLegacyCompactReducedQuarticFamily
import AdS4CFT3.ThermalHairHomogeneousCompactHorizonBandMassSlope
import AdS4CFT3.ThermalHairHomogeneousActualCompactBranchGibbs
import AdS4CFT3.ThermalHairHomogeneousCompactScalarHorizonProfile

/-! # Complete first-order thermodynamic path response of a reduced original compact quartic family

Only the actual compact mass, χ, scalar and scalar-gradient
profiles are independently required in the interior and on
the near-horizon band. The genuine nonlinear equations
construct their remaining derivative and momentum profiles.
The actual static canonical response, compact F and K
profiles, and moving scalar horizon terminal are
constructed from these same original data. The genuine
ordinary physical temperature, mixed source, scalar
horizon value and Gibbs derivatives follow, with explicit
UV profile and regular base endpoint conditions. No
independent mass-normal band, gravity, blackening, lapse
or canonical response hypothesis is needed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_reduced_compact_branch_Gibbs_law
    {γ lam μ t h:ℝ} {R:ℝ→ℝ} {m χ φ gφ:ℝ→ℝ→ℝ}
    (Q:LegacyCompactReducedQuarticFamily γ t h R m χ φ gφ)
    {δR:ℝ} (DR:HasDerivAt R δR t) (Rp:0<R t)
    (I:LegacyQuarticPhysicalInputs (R t) γ lam μ t h
      (legacyCompactChart R m) (legacyCompactChart R χ) (legacyCompactChart R φ))
    (W:LegacyWeakRegularTangent (R t) t (legacyCompactChart R χ) (legacyCompactChart R φ))
    (M:CompactHorizonBandProfile t m) (V:CompactHorizonBandProfile t φ)
    (Gφ:CompactHorizonBandProfile t gφ) (Χ:CompactHorizonBandProfile t χ)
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
    ∃Qφ:LocalMovingHorizonProfile t R (fun s r=>(legacyCompactChart R φ (s,r):ℂ)),
      let N:=γ*staticThermalEnergyScale vol G
      let T:=compactHorizonHawkingTemperature QK
      let j:=legacyWeakCompactMixedSourcePath κ α BV
      let J:=C.J.k*R t*δR/2
      let dT:=(C.staticMetric.temperature C.J.k I.H.dH (γ*R t*I.H.pH^2) I.H.pH W.a J).re
      let dj:=(C.staticMetric.boundary.source κ W.a J).re
      QH.path=compactBlackeningProfilePath R M.path∧
      Qφ.path=V.path∧(∀ᶠ s in 𝓝 t,QH.terminal s=0)∧
      (Qφ.terminal t).re=I.H.φH∧HasDerivAt (fun s=>(Qφ.terminal s).re) (W.a+I.H.pH*δR) t∧
      T t=staticHawkingTemperature C.J.k∧j t=κ*I.α-I.β∧
      (δα:ℂ)=C.staticMetric.boundary.alpha W.a J∧
      HasDerivAt T dT t∧HasDerivAt j dj t∧
      HasDerivAt (physicalMixedGibbsEnergy N (physicalNonlinearMixedEnergy γ vol G κ QE.terminal α)
          T (physicalAreaEntropy vol G R) j α)
        (-(vol*(R t)^2/(4*G))*dT-N*I.α*dj) t:=by
  let P:=Q.actual_full_compact_family DR.differentiableAt Rp
  let M₁:=CompactHorizonBandProfile.actualMassSlope DR.differentiableAt Rp γ h M V Gφ
  obtain ⟨C,QH,QK,H0,K0,zeroH,T0,j0,aD,T1,j1,GD⟩:=
    actual_original_compact_branch_Gibbs_law P DR Rp I W M M₁ Χ massH Dα
      QE BV NV zeroN E Xeq Neq (vol:=vol) (κ:=κ) GN
  obtain ⟨Qφ,φ0⟩:=actual_compact_original_scalar_profile_exists P DR Rp V
  have A:=P.actual_weak_areal_equilibria DR Rp
  obtain ⟨φbase,φD⟩:=A.actual_weak_compact_scalar_horizon_jet I W rfl DR Qφ
  exact ⟨C,QH,QK,Qφ,H0,φ0,zeroH,φbase,φD,T0,j0,aD,T1,j1,GD⟩

#print axioms actual_reduced_compact_branch_Gibbs_law
end AdS4CFT3.Scalar.Thermal.Homogeneous
