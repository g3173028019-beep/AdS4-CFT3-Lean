import AdS4CFT3.ThermalHairHomogeneousLegacyOriginalBFMovingBase

/-! # The ordinary original nonlinear BF source and response derivatives equal the canonical static matrix

The original real nonlinear on-shell family tangent has the
exact strong BF pair of the actual global canonical static metric
response. When the family's compact BF profiles are differentiable
and evaluated at the genuine moving compact radius, the actual
ordinary source and response derivatives yield a second strong
BF pair of that same Eulerian scalar variation. Strong pair
uniqueness identifies them with the same actual canonical matrix.
The base values are also the same original nonlinear BF data.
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

theorem actual_original_nonlinear_moving_BF_response
    {rH:ℝ→ℝ} {δR:ℝ} (r0:rH t=R) (r1:HasDerivAt rH δR t)
    {α:ℝ→ℂ} {α1:ℂ}
    {BV NV:ℝ→C(PhysicalCompactInterval,ℂ)} {BV1 NV1:C(PhysicalCompactInterval,ℂ)}
    (Dα:HasDerivAt α α1 t) (Db:HasDerivAt BV BV1 t) (Dn:HasDerivAt NV NV1 t)
    (zero:∀ᶠ s in 𝓝 t,NV s physicalCompactUV=0)
    (Bs:∀u∈Ioo (0:ℝ) 1,DifferentiableAt ℝ (frozenPhysicalCompactProfile (BV t)) u)
    (Ns:∀u∈Ioo (0:ℝ) 1,DifferentiableAt ℝ (frozenPhysicalCompactProfile (NV t)) u)
    (Br:Tendsto (fun u:ℝ=>u • deriv (frozenPhysicalCompactProfile (BV t)) u) (𝓝[>](0:ℝ)) (𝓝 0))
    (Nr:Tendsto (fun u:ℝ=>u • deriv (frozenPhysicalCompactProfile (NV t)) u) (𝓝[>](0:ℝ)) (𝓝 0))
    (Xeq:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,
      legacyOriginalBFValue φ s r=α s*dynBFLog μ r+BV s (movingPhysicalCompactCoordinate rH s r))
    (Neq:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,dynBFLog μ r*(legacyOriginalBFNormal φ s r-α s)=
      NV s (movingPhysicalCompactCoordinate rH s r)):
    α t=(I.α:ℂ)∧BV t physicalCompactUV=(I.β:ℂ)∧
    ∃J:ℝ,(∀r>R,qBFJacobiCurrent γ (qBFMetricLapse χ t) (qBFMetricBlack m t)
      (qBFFamilySlice φ t) (qBFParamPartial m t) (qBFParamPartial φ t) r=J)∧
      HasDerivAt α (C.staticMetric.boundary.alpha W.a J) t∧
      HasDerivAt (fun s=>BV s physicalCompactUV) (C.staticMetric.boundary.beta W.a J) t:=by
  let P:=legacyQuarticProblem R γ lam μ t h m χ φ
  let v:=realLift (qBFParamPartial φ t)
  have Rp:0<rH t:=r0.symm ▸ A.radius
  have logn:∀ᶠ r in atTop,dynBFLog μ r≠0:=by
    filter_upwards [eventually_gt_atTop μ] with r hr
    exact Complex.ofReal_ne_zero.mpr (Real.log_pos ((lt_div_iff₀ I.scalePos).mpr (by simpa only [one_mul] using hr))).ne'
  obtain ⟨dβ,X,N⟩:=physical_moving_compact_strong_BF_parameter_pair r1 Rp Dα Db Dn zero logn Bs Ns Br Nr Xeq Neq
  obtain ⟨J,H0,V,_,_⟩:=C.actual_original_parameter_response A W
  have BF:HomogeneousBFTrace P.mu P.s (masterField v)
      (masterOpticalNormal (realLift P.s) v (deriv v)) α1 (BV1 physicalCompactUV):=by
    constructor
    · apply X.congr'
      filter_upwards [eventually_gt_atTop R] with r hr
      rw [(I.actual_original_BF_parameter_jets A hr).1.deriv]
      change homogeneousBFValue (masterField v) r-α1*dynBFLog μ r=
        homogeneousBFValue (masterField v) r-dynBFLog μ r*α1
      ring
    · apply N.congr'
      filter_upwards [eventually_gt_atTop R] with r hr
      rw [(I.actual_original_BF_parameter_jets A hr).2.deriv]
      rfl
  obtain ⟨e,f⟩:=homogeneous_strong_BF_pair_unique I.scalePos V.BF BF
  obtain ⟨a,b⟩:=I.actual_original_moving_BF_base_pair A r0 zero Xeq Neq
  exact ⟨a,b,J,H0,Dα.congr_deriv e.symm,dβ.congr_deriv f.symm⟩

end LegacyQuarticCanonicalResponse

#print axioms LegacyQuarticCanonicalResponse.actual_original_nonlinear_moving_BF_response
end AdS4CFT3.Scalar.Thermal.Homogeneous
