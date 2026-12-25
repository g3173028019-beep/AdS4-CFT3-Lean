import AdS4CFT3.ThermalHairHomogeneousLegacyQuarticPhysicalBackground
import AdS4CFT3.ThermalHairHomogeneousUniformPhysicalBFLapse

/-! # Exact joint geometry readout of a genuine quartic areal family

The normalized speed and redshift of the original physical
problem can be expressed without subtracting two diverging
r² terms. These exact identities permit a joint UV limit as
the original compact profiles and the areal radius vary.
The lapse estimate uses the actual nonlinear on-shell
Einstein row and its normalized asymptotic value.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open scoped Topology

theorem original_quartic_lapse_uniform_estimate
    {R γ t h δ:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (A:QBFArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom)
    (gp:0≤γ) (D:Tendsto (qBFMetricLapse χ t) atTop (𝓝 1))
    (B:∀r>R,|r^2*deriv (qBFFamilySlice φ t) r|≤δ):
    ∀r>R,0≤1-qBFMetricLapse χ t r∧1-qBFMetricLapse χ t r≤γ*δ^2/(2*r^2):=by
  apply actual_lapse_bounded_by_inverse_square A.radius gp (fun r _=>Real.exp_pos _) _ D B
  intro r hr
  apply (A.background.lapse r hr).congr_deriv
  unfold qBFMetricLapse
  ring

theorem original_quartic_normalized_geometry
    (R γ lam μ t h:ℝ) (m χ φ:QBFArealChart→ℝ) {r:ℝ} (rn:r≠0):
    let A:=legacyQuarticProblem R γ lam μ t h m χ φ
    let F:=A.d r*(1-(1+2*m (t,r)/r)*(r⁻¹)^2)
    let V:=qBFPotential h (φ (t,r))
    let P:=r^2*A.p r
    A.s r/r^2=F∧
      r*A.Z r-2*A.s r=A.d r*(2+6*m (t,r)/r-2*γ*r^2*V)+γ*P^2*F:=by
  dsimp [legacyQuarticProblem,legacyActualWeylProblem,legacyArealSpeed,legacyArealRedshift,
    legacyArealDrive,qBFMetricBlack]
  constructor <;> field_simp [rn] <;> ring

theorem original_quartic_radial_potential_scaled
    (h r φ:ℝ):
    r^2*qBFPotential h φ= -(9/8)*(r*φ)^2+(h/4)*(r*φ)^2*φ^2:=by
  unfold qBFPotential
  ring

theorem original_quartic_UV_transverse_controls
    {R γ lam μ t h r:ℝ}
    (m χ φ:QBFArealChart→ℝ) (rp:0<r) (hp:0≤h)
    (D:qBFMetricLapse χ t r≤1)
    (B:|m (t,r)/r|≤1) (S:|r*φ (t,r)|≤1):
    let A:=legacyQuarticProblem R γ lam μ t h m χ φ
    |A.s r/r^2-A.d r|≤3*(r⁻¹)^2 ∧
      |A.M r+9/4|≤3*h*(r⁻¹)^2:=by
  dsimp only
  let A:=legacyQuarticProblem R γ lam μ t h m χ φ
  have e: A.s r/r^2=A.d r*(1-(1+2*m (t,r)/r)*(r⁻¹)^2):=
    (original_quartic_normalized_geometry R γ lam μ t h m χ φ rp.ne').1
  have d:0≤A.d r:=(Real.exp_pos _).le
  have d1:A.d r≤1:=D
  constructor
  · change |A.s r/r^2-A.d r|≤_
    rw [e,show A.d r*(1-(1+2*m (t,r)/r)*(r⁻¹)^2)-A.d r =
      -(A.d r*(1+2*m (t,r)/r)*(r⁻¹)^2) by ring,abs_neg,abs_mul,abs_mul,abs_of_nonneg d,abs_of_nonneg (sq_nonneg r⁻¹)]
    have k:|1+2*m (t,r)/r|≤3:=by
      rw [abs_le] at B ⊢
      rw [show 2*m (t,r)/r=2*(m (t,r)/r) by ring]
      constructor <;> linarith [B.1,B.2]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul d1 k (abs_nonneg _) (by norm_num:0≤(1:ℝ))).trans_eq (one_mul 3)) (sq_nonneg _)
  · change |-(9/4)+3*h*(φ (t,r))^2+9/4|≤_
    rw [show -(9/4)+3*h*(φ (t,r))^2+9/4=3*h*(φ (t,r))^2 by ring,abs_of_nonneg (by positivity:0≤3*h*(φ (t,r))^2)]
    have e0:(r*φ (t,r))^2≤1:=by
      simpa only [sq_abs,one_pow] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr S
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [inv_pow,←one_div]
    apply (le_div_iff₀ (sq_pos_of_pos rp)).mpr
    convert e0 using 1 <;> ring

#print axioms original_quartic_lapse_uniform_estimate
#print axioms original_quartic_normalized_geometry
#print axioms original_quartic_UV_transverse_controls
end AdS4CFT3.Scalar.Thermal.Homogeneous

