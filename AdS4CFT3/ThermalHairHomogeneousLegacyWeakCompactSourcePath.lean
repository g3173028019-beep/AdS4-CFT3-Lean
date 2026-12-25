import AdS4CFT3.ThermalHairHomogeneousLegacyWeakCompactTemperature
import AdS4CFT3.ThermalHairHomogeneousLegacyWeakCompactHorizonCharge
import AdS4CFT3.ThermalHairHomogeneousLegacyWeakOriginalMovingBFResponse
import AdS4CFT3.ThermalHairHomogeneousPhysicalMovingProfilePath

/-! # Actual ordinary physical source derivatives on a first-order compact moving family

Both the Hawking temperature and Robin source are genuine
nonlinear path observables. The moving compact blackening
and gravity terminals give the same true J and T′. The
ordinary UV first-order profiles give the actual α and β
variations of that same physical Jacobi solution. Thus the
two ordinary nonlinear source derivatives are precisely the
canonical static matrix columns evaluated at a,J=kRδR/2,
without a jointly C² interior or C¹ moving horizon chart.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

def legacyWeakCompactMixedSourcePath {t:ℝ} (κ:ℝ) (α:ℝ→ℝ)
    (BV:PhysicalMovingProfilePath t) (s:ℝ):ℝ:=κ*α s-(BV.terminal s).re

namespace LegacyQuarticCanonicalResponse
variable {R γ lam μ t h:ℝ} {m χ φ:QBFArealChart→ℝ}
    {I:LegacyQuarticPhysicalInputs R γ lam μ t h m χ φ}
    (C:LegacyQuarticCanonicalResponse I)
    {mom:QBFArealChart→ℝ}
    (A:LegacyUniformArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h)
      (qBFQuarticCurvature h) m χ φ mom)
    (W:LegacyWeakRegularTangent R t χ φ)
include C A W

theorem actual_weak_compact_nonlinear_source_path_jet
    {rH:ℝ→ℝ} {δR:ℝ} (r0:rH t=R) (r1:HasDerivAt rH δR t)
    (QH:LocalMovingHorizonProfile t rH (fun s r=>(qBFMetricBlack m s r:ℂ)))
    (zeroH:∀ᶠ s in 𝓝 t,QH.terminal s=0)
    (QK:LocalMovingHorizonProfile t rH (fun s r=>(legacyOriginalGravity m χ s r:ℂ)))
    (near:∀r>R,∀ᶠ s in 𝓝 t,DifferentiableAt ℝ (qBFFamilySlice m s) r)
    {α:ℝ→ℝ} {δα:ℝ} (Dα:HasDerivAt α δα t)
    (BV NV:PhysicalMovingProfilePath t)
    (zeroN:∀ᶠ s in 𝓝 t,NV.terminal s=0)
    (Xeq:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,
      legacyOriginalBFValue φ s r=(α s:ℂ)*dynBFLog μ r+BV.path s (movingPhysicalCompactCoordinate rH s r))
    (Neq:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,
      dynBFLog μ r*(legacyWeakBFNormal φ s r-(α s:ℂ))=NV.path s (movingPhysicalCompactCoordinate rH s r))
    (κ:ℝ):
    let J:=C.J.k*R*δR/2
    α t=I.α∧(δα:ℂ)=C.staticMetric.boundary.alpha W.a J∧
    compactHorizonHawkingTemperature QK t=staticHawkingTemperature C.J.k∧
    legacyWeakCompactMixedSourcePath κ α BV t=κ*I.α-I.β∧
    HasDerivAt (compactHorizonHawkingTemperature QK)
      (C.staticMetric.temperature C.J.k I.H.dH (γ*R*I.H.pH^2) I.H.pH W.a J).re t∧
    HasDerivAt (legacyWeakCompactMixedSourcePath κ α BV)
      (C.staticMetric.boundary.source κ W.a J).re t:=by
  obtain ⟨Jc,H,V,_,_⟩:=C.actual_weak_original_parameter_response A W
  have B:R<QH.outer:=by rw [←r0];exact QH.nonempty
  have Hrepr:∀r∈Ioo R QH.outer,∀ᶠ s in 𝓝 t,(qBFMetricBlack m s r:ℂ)=
      QH.path s (movingPhysicalCompactCoordinate rH s r):=by
    rw [←r0]
    exact QH.fixed_radius_representation r1.continuousAt
  have smooth:∀r∈Ioo R QH.outer,DifferentiableAt ℝ (frozenPhysicalCompactProfile (QH.path t))
      (physicalArealCompactCoordinate (rH t) r):=by rw [←r0];exact QH.smooth
  have j0:=C.actual_weak_original_compact_horizon_charge A W H V r0 r1 B QH.parameter zeroH Hrepr smooth
  obtain ⟨T0,T1⟩:=C.actual_weak_compact_original_temperature_jet A W H V near r0 r1 j0 QK
  obtain ⟨a0,b0,J',H',a1,b1⟩:=C.actual_weak_original_nonlinear_moving_BF_response A W r0 r1 Dα.ofReal_comp
    BV.parameter NV.parameter zeroN BV.radial NV.radial BV.rate NV.rate Xeq Neq
  have jj:J'=Jc:=(H' _ (lt_add_one R)).symm.trans (H _ (lt_add_one R))
  rw [jj,j0] at a1 b1
  rw [j0] at T1
  dsimp only
  have aR:α t=I.α:=Complex.ofReal_injective a0
  have aD: (δα:ℂ)=C.staticMetric.boundary.alpha W.a (C.J.k*R*δR/2:ℝ):=Dα.ofReal_comp.unique a1
  have bR:(BV.terminal t).re=I.β:=by
    simpa only [PhysicalMovingProfilePath.terminal,Complex.ofReal_re] using congrArg Complex.re b0
  have bD:HasDerivAt (fun s=>(BV.terminal s).re)
      (C.staticMetric.boundary.beta W.a (C.J.k*R*δR/2:ℝ)).re t:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt t b1
  refine ⟨aR,aD,T0,?_,T1,?_⟩
  · unfold legacyWeakCompactMixedSourcePath
    rw [aR,bR]
  · apply ((Dα.const_mul κ).sub bD).congr_deriv
    unfold StaticBoundaryMatrix.source
    rw [←aD]
    simp

end LegacyQuarticCanonicalResponse

#print axioms LegacyQuarticCanonicalResponse.actual_weak_compact_nonlinear_source_path_jet
end AdS4CFT3.Scalar.Thermal.Homogeneous
