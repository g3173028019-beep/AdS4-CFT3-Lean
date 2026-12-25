import AdS4CFT3.ThermalHairHomogeneousBackgroundStrongPhysicalBF
import AdS4CFT3.ThermalHairHomogeneousLegacyQuarticCanonicalTangent

/-! # The actual original real scalar parameter jets are the genuine optical BF variations

On the original nonlinear real chart the finite areal BF value is
r√r φ and the normal is r√r(3φ/2+r φ_r), with φ_r represented
by the original ordinary radial partial derivative. The checked
original parameter/radial mixed derivative theorem differentiates
these readouts to the actual fixed-radius Jacobi scalar and
gradient. Their complex lift equals the physical optical strong
BF variables of the exact canonical static response.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

def legacyOriginalBFValue (φ:QBFArealChart→ℝ) (t r:ℝ):ℂ:=
  dynBFWeight r*(φ (t,r):ℂ)

def legacyOriginalBFNormal (φ:QBFArealChart→ℝ) (t r:ℝ):ℂ:=
  dynBFWeight r*((3/2:ℂ)*(φ (t,r):ℂ)+(r:ℂ)*(qBFRadPartial φ t r:ℂ))

theorem legacy_original_BF_value_param_jet
    {φ:QBFArealChart→ℝ} {t r:ℝ} (H:DifferentiableAt ℝ φ (t,r)):
    HasDerivAt (fun s=>legacyOriginalBFValue φ s r)
      (dynBFWeight r*(qBFParamPartial φ t r:ℂ)) t:=
  ((qBFparam_slice_jet H).ofReal_comp).const_mul (dynBFWeight r)

theorem legacy_original_BF_normal_param_jet
    {φ:QBFArealChart→ℝ} {t r:ℝ} (H:ContDiffAt ℝ 2 φ (t,r)):
    HasDerivAt (fun s=>legacyOriginalBFNormal φ s r)
      (dynBFWeight r*((3/2:ℂ)*(qBFParamPartial φ t r:ℂ)+
        (r:ℂ)*deriv (realLift (qBFParamPartial φ t)) r)) t:=by
  have v:HasDerivAt (fun s=>(φ (s,r):ℂ)) (qBFParamPartial φ t r:ℂ) t:=
    (qBFparam_slice_jet (H.differentiableAt (by norm_num))).ofReal_comp
  have p:HasDerivAt (fun s=>(qBFRadPartial φ s r:ℂ))
      (qBFMixedCoeff φ t r:ℂ) t:=(qBFpartial_s_of_r_jet H).ofReal_comp
  have w:deriv (realLift (qBFParamPartial φ t)) r=(qBFMixedCoeff φ t r:ℂ):=
    (qBFpartial_r_of_s_jet H).ofReal_comp.deriv
  rw [w]
  exact ((v.const_mul (3/2:ℂ)).fun_add (p.const_mul (r:ℂ))).const_mul (dynBFWeight r)

theorem LegacyQuarticPhysicalInputs.actual_original_BF_parameter_jets
    {R γ lam μ t h:ℝ} {m χ φ:QBFArealChart→ℝ}
    (I:LegacyQuarticPhysicalInputs R γ lam μ t h m χ φ)
    {mom:QBFArealChart→ℝ}
    (A:QBFArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom)
    {r:ℝ} (hr:R<r):
    let P:=legacyQuarticProblem R γ lam μ t h m χ φ
    let v:=realLift (qBFParamPartial φ t)
    HasDerivAt (fun s=>legacyOriginalBFValue φ s r) (homogeneousBFValue (masterField v) r) t∧
    HasDerivAt (fun s=>legacyOriginalBFNormal φ s r)
      (homogeneousBFNormal P.s (masterField v) (masterOpticalNormal (realLift P.s) v (deriv v)) r) t:=by
  let P:=legacyQuarticProblem R γ lam μ t h m χ φ
  let v:=realLift (qBFParamPartial φ t)
  obtain ⟨x,n⟩:=actual_homogeneous_BF_readout (A.radius.trans hr)
    ((I.ends A).horizon.speed r hr).ne' v (deriv v)
  change HasDerivAt (fun s=>legacyOriginalBFValue φ s r) (homogeneousBFValue (masterField v) r) t∧
    HasDerivAt (fun s=>legacyOriginalBFNormal φ s r)
      (homogeneousBFNormal P.s (masterField v) (masterOpticalNormal (realLift P.s) v (deriv v)) r) t
  rw [x,n]
  exact ⟨legacy_original_BF_value_param_jet ((A.scalarSmooth r hr).differentiableAt (by norm_num)),
    legacy_original_BF_normal_param_jet (A.scalarSmooth r hr)⟩

#print axioms LegacyQuarticPhysicalInputs.actual_original_BF_parameter_jets
end AdS4CFT3.Scalar.Thermal.Homogeneous
