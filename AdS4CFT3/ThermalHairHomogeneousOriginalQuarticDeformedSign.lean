import AdS4CFT3.ThermalHairHomogeneousDeformedPotentialBound
import AdS4CFT3.ThermalHairHomogeneousLegacyQuarticPhysicalBackground

/-! # Explicit original finite-hair BF-deformed homogeneous potential

Write the true homogeneous S-deformed master potential in the
original real areal mass m, scalar φ and gradient p, without any
compact angular denominators or abstract geometric rate premise.
The quartic p⁴ metric backreaction terms cancel. The remaining
expression is a bald positive margin plus the physical mass,
matter-curvature, potential, and gradient corrections.

This gives an explicit sufficient small-hair positivity region.
It is not assumed that every finite-hair solution or every
near-extremal background lies in that region.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency

def originalQuarticHomogeneousDeformedBracket (γ h r m φ p:ℝ):ℝ:=
  3/4+(9/2)*(m/r)+3*h*r^2*φ^2-3*γ*r^2*qBFPotential h φ
    -2*γ*(r^2*p^2*(3*r^2-1-2*γ*r^2*qBFPotential h φ))
    +4*γ*(r^3*qBFQuarticForce h φ*p)

theorem original_quartic_homogeneous_deformed_readout
    (R γ lam μ t h:ℝ) (m χ φ:QBFArealChart→ℝ) {r:ℝ} (rn:r≠0):
    let P:=legacyQuarticProblem R γ lam μ t h m χ φ
    actualHomogeneousDeformedPotential P r=
      (P.s r/r^2)*P.d r*originalQuarticHomogeneousDeformedBracket γ h r
        (m (t,r)) (φ (t,r)) (deriv (qBFFamilySlice φ t) r):=by
  dsimp only
  rw [actual_deformed_homogeneous_UV_identity _ rn]
  unfold compactHomogeneousRemainder compactBackreactionSlope originalQuarticHomogeneousDeformedBracket
    legacyQuarticProblem legacyActualWeylProblem physicalPath physicalData E ellR
    legacyArealRedshift legacyArealSpeed legacyArealDrive qBFMetricBlack qBFQuarticCurvature
  field_simp [rn] <;> ring

theorem original_quartic_small_hair_deformed_bracket_nonneg
    {γ h r m φ p eM eP eC:ℝ} (gp:0≤γ) (hp:0≤h)
    (mass: -eM ≤ (m / r)) (potential:qBFPotential h φ≤0)
    (gradient:r^2*p^2*(3*r^2-1-2*γ*r^2*qBFPotential h φ)≤eP)
    (cross:-eC≤r^3*qBFQuarticForce h φ*p)
    (margin:(9/2)*eM+2*γ*eP+4*γ*eC≤3/4):
    0≤originalQuarticHomogeneousDeformedBracket γ h r m φ p:=by
  unfold originalQuarticHomogeneousDeformedBracket
  have M:=mul_le_mul_of_nonneg_left mass (show 0≤(9/2:ℝ) by norm_num)
  have V:0≤3*h*r^2*φ^2:=by positivity
  have Q:3*γ*r^2*qBFPotential h φ≤0:=mul_nonpos_of_nonneg_of_nonpos (by positivity) potential
  have P:=mul_le_mul_of_nonneg_left gradient (show 0≤2*γ by positivity)
  have C:=mul_le_mul_of_nonneg_left cross (show 0≤4*γ by positivity)
  linarith

theorem actual_original_quartic_small_hair_nonnegative_deformation
    {R γ lam μ t h:ℝ} {m χ φ:QBFArealChart→ℝ}
    (B:WeylBackground (legacyQuarticProblem R γ lam μ t h m χ φ))
    (hp:0≤h) (blackPos:∀r>R,0<qBFMetricBlack m t r) {eM eP eC:ℝ}
    (margin:(9/2)*eM+2*γ*eP+4*γ*eC≤3/4)
    (mass:∀r>R,-eM ≤ (m (t,r) / r))
    (potential:∀r>R,qBFPotential h (φ (t,r))≤0)
    (gradient:∀r>R,r^2*(deriv (qBFFamilySlice φ t) r)^2*
        (3*r^2-1-2*γ*r^2*qBFPotential h (φ (t,r)))≤eP)
    (cross:∀r>R,-eC≤r^3*qBFQuarticForce h (φ (t,r))*(deriv (qBFFamilySlice φ t) r)):
    ∀r>R,0≤actualHomogeneousDeformedPotential (legacyQuarticProblem R γ lam μ t h m χ φ) r:=by
  intro r hr
  let P:=legacyQuarticProblem R γ lam μ t h m χ φ
  have rp:0<r:=B.geom.radius.trans hr
  rw [original_quartic_homogeneous_deformed_readout R γ lam μ t h m χ φ rp.ne']
  have gp:0<γ:=B.gpos
  have dp:0<P.d r:=Real.exp_pos _
  have sp:0<P.s r:=mul_pos dp (blackPos r hr)
  exact mul_nonneg (mul_nonneg (div_nonneg sp.le (sq_nonneg r)) dp.le)
    (original_quartic_small_hair_deformed_bracket_nonneg gp.le hp (mass r hr) (potential r hr)
      (gradient r hr) (cross r hr) margin)

#print axioms original_quartic_homogeneous_deformed_readout
#print axioms actual_original_quartic_small_hair_nonnegative_deformation
end AdS4CFT3.Scalar.Thermal.Homogeneous
