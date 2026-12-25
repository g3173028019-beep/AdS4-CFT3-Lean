import AdS4CFT3.ThermalHairHomogeneousCompactRawMassBFConstruction
import AdS4CFT3.ThermalHairHomogeneousActualReducedCompactUVGibbs

/-! # Original dimensionless compact nonlinear family constructs its physical Gibbs response

The only UV data now used are the actual original raw
compact BF log amplitude, finite value remainder and its
weighted true radial derivatives, and the actual finite
dimensionless mass-subtracted profile. The physical α,
its ordinary derivative, all physical BF remainders and
finite energy are constructed by the exact moving-radius
log normalization and counterterms. The original
nonlinear compact equations construct the canonical
physical response and moving horizon data. The actual
ordinary physical Gibbs law and both physical independent
source derivatives follow for this same first-order
family, without separately postulated physical UV
profile data.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_raw_reduced_compact_branch_Gibbs_law
    {γ lam μ t h:ℝ} {R A:ℝ→ℝ} {m χ φ gφ:ℝ→ℝ→ℝ}
    (Q:LegacyCompactReducedQuarticFamily γ t h R m χ φ gφ)
    {δR δA:ℝ} (DR:HasDerivAt R δR t) (DA:HasDerivAt A δA t) (Rp:0<R t)
    (I:LegacyQuarticPhysicalInputs (R t) γ lam μ t h
      (legacyCompactChart R m) (legacyCompactChart R χ) (legacyCompactChart R φ))
    (W:LegacyWeakRegularTangent (R t) t (legacyCompactChart R χ) (legacyCompactChart R φ))
    (M:CompactHorizonBandProfile t m) (V:CompactHorizonBandProfile t φ)
    (Gφ:CompactHorizonBandProfile t gφ) (Χ:CompactHorizonBandProfile t χ)
    (massH:∀ᶠ s in 𝓝 t,m s 1=R s*((R s)^2-1)/2)
    (Raw:OriginalCompactRawBFExpansion t φ A) (RawM:OriginalCompactRawMassBFExpansion t γ R A m φ Raw)
    {vol G κ:ℝ} (GN:G≠0):
    let α:=compactPhysicalBFSource R A
    let δα:=(3/2)*Real.sqrt (R t)*δR*A t+backgroundBFWeight (R t)*δA
    ∃B:MovingUVProfile t R (fun s r=>legacyOriginalBFValue (legacyCompactChart R φ) s r-(α s:ℂ)*dynBFLog μ r),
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
      HasDerivAt α δα t∧
      (∀ᶠ s in 𝓝 t,NV.data.terminal s=0)∧
      T t=staticHawkingTemperature C.J.k∧j t=κ*I.α-I.β∧
      HasDerivAt T dT t∧HasDerivAt j dj t∧
      HasDerivAt (physicalMixedGibbsEnergy (γ*staticThermalEnergyScale vol G)
          (physicalNonlinearMixedEnergy γ vol G κ QE.data.terminal α)
          T (physicalAreaEntropy vol G R) j α)
        (-(vol*(R t)^2/(4*G))*dT-(γ*staticThermalEnergyScale vol G)*I.α*dj) t:=by
  obtain ⟨B,N,Dα⟩:=Raw.actual_physical_BF_data DR DA Rp I.scalePos
  obtain ⟨ME,E0⟩:=OriginalCompactRawMassBFExpansion.actual_physical_mass_subtracted_profile Raw RawM DR DA Rp I.scalePos I.γpos
  obtain ⟨NV,QE,C,QK,Nzero,_,T0,j0,T1,j1,GD⟩:=
    actual_reduced_compact_branch_Gibbs_from_UV_remainders Q DR Rp I W M V Gφ Χ massH Dα B N ME
      (vol:=vol) (κ:=κ) GN
  exact ⟨B,NV,QE,C,QK,Dα,Nzero,T0,j0,T1,j1,GD⟩

#print axioms actual_raw_reduced_compact_branch_Gibbs_law
end AdS4CFT3.Scalar.Thermal.Homogeneous
