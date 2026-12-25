import AdS4CFT3.ThermalHairHomogeneousLegacyOriginalSourcePath
import AdS4CFT3.ThermalHairHomogeneousLegacyOriginalMovingScalarTip
import AdS4CFT3.ThermalHairHomogeneousActualStaticStateHessian

/-! # The actual original family's derivatives in physical moving horizon controls

The Eulerian scalar seed a is not the derivative of the actual
nonlinear horizon scalar if the horizon moves. In the original
real family one instead has a=δφ_H−p_H δR and J=kR δR/2.
Consequently the true ordinary temperature and Robin-source
path derivatives are precisely the physical real canonical
matrix applied to these two moving horizon variations.
This connects the independent canonical radial response to
actual horizon coordinates, rather than assigning arbitrary
scalar and charge perturbations to a nonlinear chart.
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
    (A:QBFArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom)
    (W:LegacyQuarticRegularParameterTangent R t χ φ)
include C A W

theorem actual_original_nonlinear_horizon_source_path
    {rH:ℝ→ℝ} {δR δφ:ℝ} (r0:rH t=R) (r1:HasDerivAt rH δR t)
    (φtip:ContDiffAt ℝ 1 φ (t,R))
    (φmov:HasDerivAt (fun s=>φ (s,rH s)) δφ t)
    (tip:ContDiffAt ℝ 1 (fun x:ℝ×ℝ=>qBFMetricBlack m x.1 x.2) (t,R))
    (zeroH:∀ᶠ s in 𝓝 t,qBFMetricBlack m s (rH s)=0)
    (K:ContDiffAt ℝ 1 (fun x:ℝ×ℝ=>legacyOriginalGravity m χ x.1 x.2) (t,R))
    {α:ℝ→ℝ} {δα:ℝ} (Dα:HasDerivAt α δα t)
    (BV NV:PhysicalMovingProfilePath t)
    (zeroN:∀ᶠ s in 𝓝 t,NV.terminal s=0)
    (Xeq:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,
      legacyOriginalBFValue φ s r=(α s:ℂ)*dynBFLog μ r+BV.path s (movingPhysicalCompactCoordinate rH s r))
    (Neq:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,
      dynBFLog μ r*(legacyOriginalBFNormal φ s r-(α s:ℂ))=NV.path s (movingPhysicalCompactCoordinate rH s r))
    (κ vol G:ℝ):
    let H:=C.staticMetric.realStateResponse C.J.k I.H.dH (γ*R*I.H.pH^2) I.H.pH κ vol G
    let a:=δφ-I.H.pH*δR
    let J:=C.J.k*R*δR/2
    W.a=a∧δα=H.alpha a J∧
    HasDerivAt (fun s=>(legacyOriginalTemperaturePath m χ rH s,legacyOriginalMixedSourcePath κ α BV s))
      (H.temp a J,H.source a J) t:=by
  obtain ⟨_,φD⟩:=I.actual_original_moving_scalar_tip A W r0 r1 φtip
  have e:=φmov.unique φD
  have aeq:W.a=δφ-I.H.pH*δR:=by linarith
  obtain ⟨_,aD,_,_,HT,HJ⟩:=C.actual_original_nonlinear_source_path_jet A W r0 r1 tip zeroH K Dα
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
#print axioms LegacyQuarticCanonicalResponse.actual_original_nonlinear_horizon_source_path
end AdS4CFT3.Scalar.Thermal.Homogeneous
