import AdS4CFT3.ThermalHairHomogeneousLegacyOriginalMovingTemperature
import AdS4CFT3.ThermalHairHomogeneousLegacyOriginalMovingBFResponse
import AdS4CFT3.ThermalHairHomogeneousPhysicalMovingProfilePath

/-! # Actual original nonlinear mixed boundary source path

The original real scalar family's boundary source is κ α−β.
The ordinary derivative of α and β obtained from genuine moving
compact UV profiles is exactly the canonical static source
matrix. Taken with the true ordinary Hawking temperature
derivative this gives the actual path derivative of the two
physical sources for the same original nonlinear saddle.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

def legacyOriginalMixedSourcePath {t:ℝ} (κ:ℝ) (α:ℝ→ℝ)
    (BV:PhysicalMovingProfilePath t) (s:ℝ):ℝ:=κ*α s-(BV.terminal s).re

namespace LegacyQuarticCanonicalResponse
variable {R γ lam μ t h:ℝ} {m χ φ:QBFArealChart→ℝ}
    {I:LegacyQuarticPhysicalInputs R γ lam μ t h m χ φ}
    (C:LegacyQuarticCanonicalResponse I)
    {mom:QBFArealChart→ℝ}
    (A:QBFArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom)
    (W:LegacyQuarticRegularParameterTangent R t χ φ)
include C A W

theorem actual_original_nonlinear_source_path_jet
    {rH:ℝ→ℝ} {δR:ℝ} (r0:rH t=R) (r1:HasDerivAt rH δR t)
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
    (κ:ℝ):
    let J:=C.J.k*R*δR/2
    α t=I.α∧(δα:ℂ)=C.staticMetric.boundary.alpha W.a J∧
    legacyOriginalTemperaturePath m χ rH t=staticHawkingTemperature C.J.k∧
    legacyOriginalMixedSourcePath κ α BV t=κ*I.α-I.β∧
    HasDerivAt (legacyOriginalTemperaturePath m χ rH)
      (C.staticMetric.temperature C.J.k I.H.dH (γ*R*I.H.pH^2) I.H.pH W.a J).re t∧
    HasDerivAt (legacyOriginalMixedSourcePath κ α BV)
      (C.staticMetric.boundary.source κ W.a J).re t:=by
  obtain ⟨Jc,H,V,_,_⟩:=C.actual_original_parameter_response A W
  obtain ⟨j0,T0,T1⟩:=C.actual_original_nonlinear_temperature_derivative A W H V r0 r1 tip zeroH K
  obtain ⟨a0,b0,J',H',a1,b1⟩:=C.actual_original_nonlinear_moving_BF_response A W r0 r1 Dα.ofReal_comp
    BV.parameter NV.parameter zeroN BV.radial NV.radial BV.rate NV.rate Xeq Neq
  have jj:J'=Jc:=(H' _ (lt_add_one R)).symm.trans (H _ (lt_add_one R))
  rw [jj] at a1 b1
  rw [j0] at a1 b1 T1
  dsimp only
  have aR:α t=I.α:=Complex.ofReal_injective a0
  have aD: (δα:ℂ)=C.staticMetric.boundary.alpha W.a (C.J.k*R*δR/2:ℝ):=Dα.ofReal_comp.unique a1
  have bR:(BV.terminal t).re=I.β:=by
    simpa only [PhysicalMovingProfilePath.terminal,Complex.ofReal_re] using congrArg Complex.re b0
  have bD:HasDerivAt (fun s=>(BV.terminal s).re)
      (C.staticMetric.boundary.beta W.a (C.J.k*R*δR/2:ℝ)).re t:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt t b1
  refine ⟨aR,aD,T0,?_,T1,?_⟩
  · unfold legacyOriginalMixedSourcePath
    rw [aR,bR]
  · apply ((Dα.const_mul κ).sub bD).congr_deriv
    unfold StaticBoundaryMatrix.source
    rw [←aD]
    simp

end LegacyQuarticCanonicalResponse
#print axioms LegacyQuarticCanonicalResponse.actual_original_nonlinear_source_path_jet
end AdS4CFT3.Scalar.Thermal.Homogeneous
