import AdS4CFT3.ThermalHairHomogeneousOriginalQuarticDeformedSign
import AdS4CFT3.ThermalHairHomogeneousNonnegativeDeformationStability
import AdS4CFT3.ThermalHairHomogeneousLegacyQuarticCanonicalResponse

/-! # An explicit weighted small-hair homogeneous Robin stability region

The exact original deformed potential carries a uniform bald
margin 3/4. The original finite-mass, scalar force and gradient
perturbations can be controlled using the natural compact
weights r² p and r V′, with no asymptotic cutoff and no
assumed spectral Dirichlet freedom. Positive or zero physical
fixed-entropy curvature then excludes all regular homogeneous
nonstatic Robin growing modes. This is a sufficient region on
the actual original on-shell background, not a claim that
all hairy branches satisfy the bounds.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem quartic_potential_nonpos_of_weighted_amplitude {h φ:ℝ} (small:h*φ^2≤9/2):
    qBFPotential h φ≤0:=by
  have hv:(h*φ^2/4-9/8)≤0:=by linarith
  have v: qBFPotential h φ=(h*φ^2/4-9/8)*φ^2:=by unfold qBFPotential;ring
  rw [v]
  exact mul_nonpos_of_nonpos_of_nonneg hv (sq_nonneg _)

theorem weighted_small_hair_gradient_bound {γ r p V ep eV:ℝ}
    (gp:0≤γ) (rn:r≠0) (ep0:0≤ep) (eV0:0≤eV)
    (grad:|r^2*p|≤ep) (pot:-eV≤V):
    r^2*p^2*(3*r^2-1-2*γ*r^2*V)≤ep^2*(3+2*γ*eV):=by
  have H:(r^2*p)^2≤ep^2:=by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (r^2*p)) ep0).mpr grad
  have L:3-(r⁻¹)^2-2*γ*V≤3+2*γ*eV:=by
    have h:=mul_le_mul_of_nonneg_left pot (show 0≤2*γ by positivity)
    linarith [sq_nonneg (r⁻¹)]
  have E:r^2*p^2*(3*r^2-1-2*γ*r^2*V)=(r^2*p)^2*(3-(r⁻¹)^2-2*γ*V):=by
    field_simp [rn] <;> ring
  rw [E]
  calc
    (r^2*p)^2*(3-(r⁻¹)^2-2*γ*V)≤(r^2*p)^2*(3+2*γ*eV):=mul_le_mul_of_nonneg_left L (sq_nonneg _)
    _≤ep^2*(3+2*γ*eV):=mul_le_mul_of_nonneg_right H (by positivity)

theorem weighted_small_hair_force_cross_bound {r p Vp ep eQ:ℝ}
    (gp:0≤ep) (gQ:0≤eQ) (grad:|r^2*p|≤ep) (force:|r*Vp|≤eQ):
    -(ep*eQ)≤r^3*Vp*p:=by
  have H:=mul_le_mul grad force (abs_nonneg _) gp
  rw [←abs_mul] at H
  have E:r^2*p*(r*Vp)=r^3*Vp*p:=by ring
  rw [E] at H
  exact (neg_le_neg H).trans (neg_abs_le _)

theorem actual_original_weighted_small_hair_nonnegative_deformation
    {R γ lam μ t h:ℝ} {m χ φ:QBFArealChart→ℝ}
    (I:LegacyQuarticPhysicalInputs R γ lam μ t h m χ φ) (C:LegacyQuarticCanonicalResponse I)
    (hp:0≤h) {eM eP eQ eV:ℝ} (ep:0≤eP) (eq:0≤eQ) (ev:0≤eV)
    (margin:(9/2)*eM+2*γ*(eP^2*(3+2*γ*eV))+4*γ*(eP*eQ)≤3/4)
    (mass:∀r>R,-eM≤(m (t,r)/r))
    (amplitude:∀r>R,h*(φ (t,r))^2≤9/2)
    (potential:∀r>R,-eV≤qBFPotential h (φ (t,r)))
    (gradient:∀r>R,|r^2*deriv (qBFFamilySlice φ t) r|≤eP)
    (force:∀r>R,|r*qBFQuarticForce h (φ (t,r))|≤eQ):
    ∀r>R,0≤actualHomogeneousDeformedPotential (legacyQuarticProblem R γ lam μ t h m χ φ) r:=by
  apply actual_original_quartic_small_hair_nonnegative_deformation C.background hp I.blackPos margin mass
  · intro r hr
    exact quartic_potential_nonpos_of_weighted_amplitude (amplitude r hr)
  · intro r hr
    exact weighted_small_hair_gradient_bound I.γpos.le (C.horizon.radius.trans hr).ne' ep ev (gradient r hr) (potential r hr)
  · intro r hr
    exact weighted_small_hair_force_cross_bound ep eq (gradient r hr) (force r hr)

theorem actual_original_weighted_small_hair_no_homogeneous_Robin_growth
    {R γ lam μ t h:ℝ} {m χ φ:QBFArealChart→ℝ}
    (I:LegacyQuarticPhysicalInputs R γ lam μ t h m χ φ) (C:LegacyQuarticCanonicalResponse I)
    (hp:0≤h) {eM eP eQ eV:ℝ} (ep:0≤eP) (eq:0≤eQ) (ev:0≤eV)
    (margin:(9/2)*eM+2*γ*(eP^2*(3+2*γ*eV))+4*γ*(eP*eQ)≤3/4)
    (mass:∀r>R,-eM≤(m (t,r)/r))
    (amplitude:∀r>R,h*(φ (t,r))^2≤9/2)
    (potential:∀r>R,-eV≤qBFPotential h (φ (t,r)))
    (gradient:∀r>R,|r^2*deriv (qBFFamilySlice φ t) r|≤eP)
    (force:∀r>R,|r*qBFQuarticForce h (φ (t,r))|≤eQ)
    (κ vol G:ℝ) (vp:0<vol) (gp:0<G) (a0:C.J.α 0≠0)
    (curvature:0≤(C.staticMetric.realStateResponse C.J.k I.H.dH (γ*R*I.H.pH^2) I.H.pH κ vol G).hαα):
    ∀z∈openLaplace,¬actualRegularHomogeneousRobinMode (legacyQuarticProblem R γ lam μ t h m χ φ) C.τ κ z:=by
  have U:=actual_original_weighted_small_hair_nonnegative_deformation I C hp ep eq ev margin mass amplitude potential gradient force
  exact C.staticMetric.actual_nonnegative_deformation_no_growth_from_fixed_entropy_curvature
    C.J C.background C.horizon U κ vol G vp gp a0 curvature

#print axioms actual_original_weighted_small_hair_nonnegative_deformation
#print axioms actual_original_weighted_small_hair_no_homogeneous_Robin_growth
end AdS4CFT3.Scalar.Thermal.Homogeneous
