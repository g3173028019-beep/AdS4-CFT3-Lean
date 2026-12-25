import AdS4CFT3.ThermalHairHomogeneousActualReducedCompactBranchGibbs
import AdS4CFT3.ThermalHairHomogeneousReducedCompactExteriorScalarRadial
import AdS4CFT3.ThermalHairHomogeneousMovingUVEnergyProfile
import AdS4CFT3.ThermalHairHomogeneousCompactBFNormalProfile

/-! # Reduced original moving compact branch with constructed physical UV energy and normal

The actual original compact family supplies genuine mass,
χ, scalar and scalar-gradient first jets and nonlinear
equations. The physical horizon, temperature and momentum
profiles are constructed by the preceding results.
The true UV BF value remainder and its two weighted
compact radial derivatives construct the true strong BF
normal profile. The genuine finite mass-subtracted UV
profile constructs the physical finite energy profile.
All terminals are actual nearby nonlinear limits, not
independent finite cutoff assignments. The original
normalized Gibbs law and physical source derivatives
then follow from this single first-order compact family.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_reduced_compact_branch_Gibbs_from_UV_remainders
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
    (B:MovingUVProfile t R (fun s r=>legacyOriginalBFValue (legacyCompactChart R φ) s r-
      (α s:ℂ)*dynBFLog μ r))
    (N:CompactBFValueWeightedNormalData B)
    (ME:MovingUVProfile t R (legacyBFMassLogSubtracted μ γ (legacyCompactChart R m)
      (legacyCompactChart R φ) α))
    {vol G κ:ℝ} (GN:G≠0):
    ∃NV:MovingUVProfile t R (fun s r=>dynBFLog μ r*(legacyWeakBFNormal (legacyCompactChart R φ) s r-(α s:ℂ))),
    ∃QE:MovingUVProfile t R (legacyOriginalComplexEnergyCutoff μ γ (legacyCompactChart R m) (legacyCompactChart R φ)),
    ∃C:LegacyQuarticCanonicalResponse I,
    ∃QK:LocalMovingHorizonProfile t R
      (fun s r=>(legacyOriginalGravity (legacyCompactChart R m) (legacyCompactChart R χ) s r:ℂ)),
      let T:=compactHorizonHawkingTemperature QK
      let j:=legacyWeakCompactMixedSourcePath κ α B.data
      let J:=C.J.k*R t*δR/2
      let dT:=(C.staticMetric.temperature C.J.k I.H.dH (γ*R t*I.H.pH^2) I.H.pH W.a J).re
      let dj:=(C.staticMetric.boundary.source κ W.a J).re
      (∀ᶠ s in 𝓝 t,NV.data.terminal s=0)∧
      (∀ᶠ s in 𝓝 t,QE.data.terminal s=ME.data.terminal s-(α s:ℂ)*B.data.terminal s)∧
      T t=staticHawkingTemperature C.J.k∧j t=κ*I.α-I.β∧
      HasDerivAt T dT t∧HasDerivAt j dj t∧
      HasDerivAt (physicalMixedGibbsEnergy (γ*staticThermalEnergyScale vol G)
          (physicalNonlinearMixedEnergy γ vol G κ QE.data.terminal α)
          T (physicalAreaEntropy vol G R) j α)
        (-(vol*(R t)^2/(4*G))*dT-(γ*staticThermalEnergyScale vol G)*I.α*dj) t:=by
  obtain ⟨NV,Nzero⟩:=CompactBFValueWeightedNormalData.actual_strong_normal_profile B N DR Rp I.scalePos
    (Q.actual_nearby_exterior_scalar_radial DR.continuousAt Rp)
  obtain ⟨QE,E0⟩:=actual_moving_UV_energy_profile DR Rp I.scalePos Dα B ME
  have Eb:=QE.fixed_radius_representation DR.continuousAt Rp
  have Xb:=B.actual_BF_value_fixed_radius DR.continuousAt Rp
  have Nb:=NV.fixed_radius_representation DR.continuousAt Rp
  obtain ⟨C,QH,QK,Qφ,H0,φ0,Hzero,φbase,φD,T0,j0,aD,T1,j1,GD⟩:=
    actual_reduced_compact_branch_Gibbs_law Q DR Rp I W M V Gφ Χ massH Dα QE.data B.data NV.data
      Nzero Eb Xb Nb (vol:=vol) (κ:=κ) GN
  exact ⟨NV,QE,C,QK,Nzero,E0,T0,j0,T1,j1,GD⟩

#print axioms actual_reduced_compact_branch_Gibbs_from_UV_remainders
end AdS4CFT3.Scalar.Thermal.Homogeneous
