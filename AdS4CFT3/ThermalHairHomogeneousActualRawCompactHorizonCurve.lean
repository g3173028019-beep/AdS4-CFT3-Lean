import AdS4CFT3.ThermalHairHomogeneousActualRawReducedCompactGibbs
import AdS4CFT3.ThermalHairHomogeneousPhysicalHorizonCurveChart
import AdS4CFT3.ThermalHairHomogeneousActualCanonicalStaticReadoutUnique

/-! # Actual raw compact Einstein--KG branches realize physical horizon response curves

The genuine nonlinear local compact branch constructed from the
original dimensionless BF amplitudes and finite mass profile gives
a curve in physical horizon control, source and thermodynamic state
space. Every component is the actual moving horizon terminal or the
actual physical renormalized UV terminal of this same branch. Its
ordinary derivatives match a single canonical finite-hair response
matrix and Legendre work covector.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_raw_compact_branch_physical_horizon_curve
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
    ∃B:MovingUVProfile t R (fun s r=>legacyOriginalBFValue (legacyCompactChart R φ) s r-(α s:ℂ)*dynBFLog μ r),
    ∃QE:MovingUVProfile t R (legacyOriginalComplexEnergyCutoff μ γ (legacyCompactChart R m) (legacyCompactChart R φ)),
    ∃C:LegacyQuarticCanonicalResponse I,
    ∃Qφ:LocalMovingHorizonProfile t R (fun s r=>(legacyCompactChart R φ (s,r):ℂ)),
    ∃QK:LocalMovingHorizonProfile t R
      (fun s r=>(legacyOriginalGravity (legacyCompactChart R m) (legacyCompactChart R χ) s r:ℂ)),
      let H:=C.staticMetric.realStateResponse C.J.k I.H.dH (γ*(R t)*I.H.pH^2) I.H.pH κ vol G
      let T:=compactHorizonHawkingTemperature QK
      let j:=legacyWeakCompactMixedSourcePath κ α B.data
      ∃U:PhysicalHorizonResponseCurve H I.H.pH (C.J.k*R t/2)
        (I.H.φH,R t) (vol*(R t)^2/(4*G),I.α),
        U.t=t∧U.horizon=(fun s=>((Qφ.terminal s).re,R s))∧
        U.source=(fun s=>(T s,j s))∧
        U.state=(fun s=>(physicalAreaEntropy vol G R s,α s))∧
        U.gibbs=physicalMixedGibbsEnergy H.N
          (physicalNonlinearMixedEnergy γ vol G κ QE.data.terminal α)
          T (physicalAreaEntropy vol G R) j α∧
        U.tangent=(W.a+I.H.pH*δR,δR)∧Qφ.path=V.path∧
        U.source t=(staticHawkingTemperature C.J.k,κ*I.α-I.β):=by
  let α:=compactPhysicalBFSource R A
  let δα:=(3/2)*Real.sqrt (R t)*δR*A t+backgroundBFWeight (R t)*δA
  obtain ⟨B,N,Dα⟩:=Raw.actual_physical_BF_data DR DA Rp I.scalePos
  obtain ⟨ME,_⟩:=OriginalCompactRawMassBFExpansion.actual_physical_mass_subtracted_profile Raw RawM DR DA Rp I.scalePos I.γpos
  obtain ⟨NV,Nzero⟩:=CompactBFValueWeightedNormalData.actual_strong_normal_profile B N DR Rp I.scalePos
    (Q.actual_nearby_exterior_scalar_radial DR.continuousAt Rp)
  obtain ⟨QE,_⟩:=actual_moving_UV_energy_profile DR Rp I.scalePos Dα B ME
  have Eb:=QE.fixed_radius_representation DR.continuousAt Rp
  have Xb:=B.actual_BF_value_fixed_radius DR.continuousAt Rp
  have Nb:=NV.fixed_radius_representation DR.continuousAt Rp
  obtain ⟨C,QH,QK,Qφ,_,φ0,Hzero,φbase,φD,T0,j0,aD,T1,j1,GD⟩:=
    actual_reduced_compact_branch_Gibbs_law Q DR Rp I W M V Gφ Χ massH Dα QE.data B.data NV.data
      Nzero Eb Xb Nb (vol:=vol) (κ:=κ) GN
  let P:=Q.actual_full_compact_family DR.differentiableAt Rp
  have E:=P.actual_weak_areal_equilibria DR Rp
  have near:=P.nearby_areal_mass_differentiability DR.continuousAt Rp
  obtain ⟨a0,_,_,_,_,_⟩:=C.actual_weak_compact_nonlinear_source_path_jet E W rfl DR QH Hzero QK near
    Dα B.data NV.data Nzero Xb Nb κ
  let H:=C.staticMetric.realStateResponse C.J.k I.H.dH (γ*(R t)*I.H.pH^2) I.H.pH κ vol G
  let v:ℝ×ℝ:=(W.a+I.H.pH*δR,δR)
  let u:=C.J.k*R t/2
  let T:=compactHorizonHawkingTemperature QK
  let j:=legacyWeakCompactMixedSourcePath κ α B.data
  let S:=physicalAreaEntropy vol G R
  let g:=physicalMixedGibbsEnergy H.N (physicalNonlinearMixedEnergy γ vol G κ QE.data.terminal α) T S j α
  have ea:v.1-I.H.pH*v.2=W.a:=by dsimp [v];ring
  have eJ:u*v.2=C.J.k*R t*δR/2:=by dsimp [u,v];ring
  have st:=H.horizon_source_jacobian_apply I.H.pH u v
  rw [ea,eJ] at st
  have sT:H.temp W.a (C.J.k*R t*δR/2)=
      (C.staticMetric.temperature C.J.k I.H.dH (γ*R t*I.H.pH^2) I.H.pH W.a (C.J.k*R t*δR/2)).re:=by
    rw [←C.staticMetric.thermal_matrix_temperature (κ:=κ)]
    simp [H,StaticMetricBasis.realStateResponse,RealStaticStateResponse.temp,ThermalSourceMatrix.temp,Complex.add_re,Complex.mul_re]
  have sj:H.source W.a (C.J.k*R t*δR/2)=
      (C.staticMetric.boundary.source κ W.a (C.J.k*R t*δR/2)).re:=by
    rw [←C.staticMetric.thermal_matrix_scalar_source C.J.k I.H.dH (γ*R t*I.H.pH^2) I.H.pH]
    simp [H,StaticMetricBasis.realStateResponse,RealStaticStateResponse.source,ThermalSourceMatrix.source,Complex.add_re,Complex.mul_re]
  have sa:H.alpha W.a (C.J.k*R t*δR/2)=δα:=by
    have e:=congrArg Complex.re aD
    rw [←C.staticMetric.thermal_matrix_scalar_response C.J.k I.H.dH (γ*R t*I.H.pH^2) I.H.pH κ] at e
    simpa [H,StaticMetricBasis.realStateResponse,RealStaticStateResponse.alpha,ThermalSourceMatrix.alpha,
      Complex.add_re,Complex.mul_re,δα] using e.symm
  have sS:H.entropy (C.J.k*R t*δR/2)=staticHorizonEntropyDerivative vol G (R t) δR:=by
    simp only [H,StaticMetricBasis.realStateResponse,RealStaticStateResponse.entropy,staticHorizonEntropyDerivative]
    field_simp [GN,C.horizon.gravity.ne'] <;> ring
  have sj0:HasDerivAt (fun s=>(T s,j s)) (H.horizonSourceJacobian I.H.pH u v) t:=by
    rw [st,sT,sj]
    push_cast at T1 j1
    exact T1.prodMk j1
  have ss:HasDerivAt (fun s=>(S s,α s)) (H.horizonStateJacobian I.H.pH u v) t:=by
    rw [H.horizon_state_jacobian_apply,ea,eJ,sS,sa]
    exact (physical_area_entropy_path_jet rfl DR).prodMk Dα
  have gg:HasDerivAt g (physicalThermalWork (vol*(R t)^2/(4*G),I.α) H.N
      (H.horizonSourceJacobian I.H.pH u v)) t:=by
    rw [st,sT,sj]
    have hn:H.N=γ*staticThermalEnergyScale vol G:=rfl
    push_cast at GD
    apply GD.congr_deriv
    simp [physicalThermalWork,hn,smul_eq_mul]
    ring
  let U:PhysicalHorizonResponseCurve H I.H.pH u (I.H.φH,R t) (vol*(R t)^2/(4*G),I.α):=
    ⟨t,(fun s=>((Qφ.terminal s).re,R s)),(fun s=>(T s,j s)),(fun s=>(S s,α s)),g,v,
      by simp [φbase],by simp [S,physicalAreaEntropy]; exact a0,φD.prodMk DR,sj0,ss,gg⟩
  exact ⟨B,QE,C,Qφ,QK,U,rfl,rfl,rfl,rfl,rfl,rfl,φ0,Prod.ext T0 j0⟩

#print axioms actual_raw_compact_branch_physical_horizon_curve
end AdS4CFT3.Scalar.Thermal.Homogeneous
