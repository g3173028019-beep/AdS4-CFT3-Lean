import AdS4CFT3.ThermalHairHomogeneousUniformSmallHairFamilyStability
import AdS4CFT3.ThermalHairHomogeneousCompactPhysicalWeightReadout

/-! # Exact compact weighted envelopes imply the physical small-hair criterion

The historical compact family uses u=(R/r)². For R near one,
the uniform compact weights √u m, φ/√u and √u φ_u control
the physical areal quantities m/r, φ, r²φ_r and rV′.
These exact readouts do not assume a separate weighted physical
radial profile convergence. In particular small weighted compact
Banach profiles suffice for the actual homogeneous stability
region once the fixed-entropy physical scalar curvature has
the stable sign.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_compact_original_weighted_small_hair_stability
    {R:ℝ→ℝ} {m χ φ:ℝ→ℝ→ℝ} {s γ lam μ h:ℝ}
    {I:LegacyQuarticPhysicalInputs (R s) γ lam μ s h (legacyCompactChart R m) (legacyCompactChart R χ) (legacyCompactChart R φ)}
    (C:LegacyQuarticCanonicalResponse I)
    (hp:0≤h) {δ:ℝ} (dp:0≤δ) (RL:1/2≤R s) (RH:R s≤2)
    (D:∀u∈Ioo (0:ℝ) 1,DifferentiableAt ℝ (φ s) u)
    (mass:∀u∈Ioo (0:ℝ) 1,|Real.sqrt u*m s u|≤δ)
    (value:∀u∈Ioo (0:ℝ) 1,|φ s u/Real.sqrt u|≤δ)
    (gradient:∀u∈Ioo (0:ℝ) 1,|Real.sqrt u*deriv (φ s) u|≤δ)
    (margin:homogeneousSmallHairMargin γ (compactToPhysicalSmallHairEnvelope h δ)≤3/4)
    (amp:h*(compactToPhysicalSmallHairEnvelope h δ)^2≤9/2)
    (κ vol G:ℝ) (vp:0<vol) (gp:0<G)
    (curv:0≤(C.staticMetric.realStateResponse C.J.k I.H.dH (γ*(R s)*I.H.pH^2) I.H.pH κ vol G).hαα):
    ∀z∈openLaplace,¬actualRegularHomogeneousRobinMode
      (legacyQuarticProblem (R s) γ lam μ s h (legacyCompactChart R m) (legacyCompactChart R χ) (legacyCompactChart R φ)) C.τ κ z:=by
  have H:=compact_weighted_bounds_to_physical_small_hair hp dp RL RH D mass value gradient
  exact C.actual_original_uniform_small_hair_homogeneous_Robin_stability hp
    (compact_small_hair_envelope_nonneg hp dp) margin amp
    (fun r hr=>(H r hr).1) (fun r hr=>(H r hr).2.1)
    (fun r hr=>(H r hr).2.2.1) (fun r hr=>(H r hr).2.2.2) κ vol G vp gp curv

#print axioms actual_compact_original_weighted_small_hair_stability
end AdS4CFT3.Scalar.Thermal.Homogeneous
