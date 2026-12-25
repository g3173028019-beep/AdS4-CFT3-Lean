import AdS4CFT3.ThermalHairHomogeneousOriginalDeformedUVLimit
import AdS4CFT3.ThermalHairHomogeneousActualNonnegativeStaticSource
import AdS4CFT3.ThermalHairHomogeneousOriginalWeightedSmallHairStability

/-! # Full sufficient original finite-hair homogeneous stability without a static-source premise

The original true quartic BF geometry gives Udef→3/4 at infinity.
Global nonnegative deformation therefore implies strict positive
load somewhere. The true static normalized BF pair gives α₀>0
automatically. Hence the explicit weighted small-hair region and
nonnegative actual fixed-entropy curvature suffice for absence of
all regular homogeneous positive-Laplace Robin frequencies, with
no independent static-source or Dirichlet-freedom hypothesis.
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

theorem actual_nonnegative_deformation_static_source_pos
    (nonneg:∀r>R,0≤actualHomogeneousDeformedPotential (legacyQuarticProblem R γ lam μ t h m χ φ) r):
    0<(C.J.α 0).re:=by
  have U:=actual_original_quartic_deformed_UV_limit I
  have near:∀ᶠ r in atTop,0<actualHomogeneousDeformedPotential (legacyQuarticProblem R γ lam μ t h m χ φ) r:=
    U.eventually (Ioi_mem_nhds (show 0<(3/4:ℝ) by norm_num))
  obtain ⟨r,rr,rp⟩:=((eventually_gt_atTop R).and near).exists
  exact (C.J.actual_nonnegative_deformation_static_positive_pair C.background C.horizon nonneg).2 ⟨r,rr,rp⟩

theorem actual_original_nonnegative_deformation_no_Robin_growth
    (nonneg:∀r>R,0≤actualHomogeneousDeformedPotential (legacyQuarticProblem R γ lam μ t h m χ φ) r)
    (κ vol G:ℝ) (vp:0<vol) (gp:0<G)
    (curvature:0≤(C.staticMetric.realStateResponse C.J.k I.H.dH (γ*R*I.H.pH^2) I.H.pH κ vol G).hαα):
    ∀z∈openLaplace,¬actualRegularHomogeneousRobinMode (legacyQuarticProblem R γ lam μ t h m χ φ) C.τ κ z:=by
  have ap:=C.actual_nonnegative_deformation_static_source_pos nonneg
  have a0:C.J.α 0≠0:=fun e=>ap.ne' (by rw [e,Complex.zero_re])
  exact C.staticMetric.actual_nonnegative_deformation_no_growth_from_fixed_entropy_curvature
    C.J C.background C.horizon nonneg κ vol G vp gp a0 curvature

theorem actual_original_weighted_small_hair_full_homogeneous_Robin_stability
    (hp:0≤h) {eM eP eQ eV:ℝ} (ep:0≤eP) (eq:0≤eQ) (ev:0≤eV)
    (margin:(9/2)*eM+2*γ*(eP^2*(3+2*γ*eV))+4*γ*(eP*eQ)≤3/4)
    (mass:∀r>R,-eM≤(m (t,r)/r))
    (amplitude:∀r>R,h*(φ (t,r))^2≤9/2)
    (potential:∀r>R,-eV≤qBFPotential h (φ (t,r)))
    (gradient:∀r>R,|r^2*deriv (qBFFamilySlice φ t) r|≤eP)
    (force:∀r>R,|r*qBFQuarticForce h (φ (t,r))|≤eQ)
    (κ vol G:ℝ) (vp:0<vol) (gp:0<G)
    (curvature:0≤(C.staticMetric.realStateResponse C.J.k I.H.dH (γ*R*I.H.pH^2) I.H.pH κ vol G).hαα):
    ∀z∈openLaplace,¬actualRegularHomogeneousRobinMode (legacyQuarticProblem R γ lam μ t h m χ φ) C.τ κ z:=
  C.actual_original_nonnegative_deformation_no_Robin_growth
    (actual_original_weighted_small_hair_nonnegative_deformation I C hp ep eq ev margin mass amplitude potential gradient force)
    κ vol G vp gp curvature

end LegacyQuarticCanonicalResponse

#print axioms LegacyQuarticCanonicalResponse.actual_original_weighted_small_hair_full_homogeneous_Robin_stability
end AdS4CFT3.Scalar.Thermal.Homogeneous
