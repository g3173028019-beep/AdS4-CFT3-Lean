import AdS4CFT3.ThermalHairHomogeneousLegacyWeakCompactSourcePath
import AdS4CFT3.ThermalHairHomogeneousCompactScalarHorizonProfile
import AdS4CFT3.ThermalHairHomogeneousActualStaticStateHessian

/-! # True physical moving horizon source controls of the first-order compact original family

The ordinary φ_H derivative is the true moving compact
scalar terminal derivative, giving a=δφ_H−p_H δR and
J=kRδR/2. The actual ordinary temperature and Robin-source
path derivatives are precisely the real canonical static
matrix evaluated in these actual physical horizon
coordinates. No joint C² interior or C¹ moving horizon
extension is needed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

namespace LegacyQuarticCanonicalResponse
variable {R γ lam μ t h:ℝ} {m χ φ:QBFArealChart→ℝ}
    {I:LegacyQuarticPhysicalInputs R γ lam μ t h m χ φ}
    (C:LegacyQuarticCanonicalResponse I)
    {mom:QBFArealChart→ℝ}
    (A:LegacyUniformArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom)
    (W:LegacyWeakRegularTangent R t χ φ)
include C A W

theorem actual_weak_compact_nonlinear_horizon_source_path
    {rH:ℝ→ℝ} {δR δφ:ℝ} (r0:rH t=R) (r1:HasDerivAt rH δR t)
    (Qφ:LocalMovingHorizonProfile t rH (fun s r=>(φ (s,r):ℂ)))
    (φmov:HasDerivAt (fun s=>(Qφ.terminal s).re) δφ t)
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
    (κ vol G:ℝ):
    let H:=C.staticMetric.realStateResponse C.J.k I.H.dH (γ*R*I.H.pH^2) I.H.pH κ vol G
    let a:=δφ-I.H.pH*δR
    let J:=C.J.k*R*δR/2
    W.a=a∧δα=H.alpha a J∧
    HasDerivAt (fun s=>(compactHorizonHawkingTemperature QK s,legacyWeakCompactMixedSourcePath κ α BV s))
      (H.temp a J,H.source a J) t:=by
  obtain ⟨_,φD⟩:=A.actual_weak_compact_scalar_horizon_jet I W r0 r1 Qφ
  have e:=φmov.unique φD
  have aeq:W.a=δφ-I.H.pH*δR:=by linarith
  obtain ⟨_,aD,_,_,HT,HJ⟩:=C.actual_weak_compact_nonlinear_source_path_jet A W r0 r1 QH zeroH QK near Dα
    BV NV zeroN Xeq Neq κ
  let M:=C.staticMetric.thermalSourceMatrix C.J.k I.H.dH (γ*R*I.H.pH^2) I.H.pH κ
  rw [←C.staticMetric.thermal_matrix_temperature (κ:=κ)] at HT
  rw [←C.staticMetric.thermal_matrix_scalar_source C.J.k I.H.dH (γ*R*I.H.pH^2) I.H.pH] at HJ
  rw [←C.staticMetric.thermal_matrix_scalar_response C.J.k I.H.dH (γ*R*I.H.pH^2) I.H.pH κ] at aD
  rw [aeq] at aD HT HJ
  have ae:=congrArg Complex.re aD
  dsimp only
  refine ⟨aeq,?_,(HT.prodMk HJ).congr_deriv ?_⟩
  · simpa [StaticMetricBasis.realStateResponse,RealStaticStateResponse.alpha,ThermalSourceMatrix.alpha,
      Complex.add_re,Complex.mul_re] using ae
  · apply Prod.ext <;>
      simp [StaticMetricBasis.realStateResponse,RealStaticStateResponse.temp,RealStaticStateResponse.source,
        ThermalSourceMatrix.temp,ThermalSourceMatrix.source,Complex.add_re,Complex.mul_re]

end LegacyQuarticCanonicalResponse
#print axioms LegacyQuarticCanonicalResponse.actual_weak_compact_nonlinear_horizon_source_path
end AdS4CFT3.Scalar.Thermal.Homogeneous
