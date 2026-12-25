import AdS4CFT3.ThermalHairHomogeneousCompactOriginalSolvedCoefficients
import AdS4CFT3.ThermalHairHomogeneousMovingCompactHorizonFromAreal

/-! # Ordinary compact radial differentiability of the genuine solved coefficients

At any 0<u<1, positive radius gives a nonsingular
coordinate inverse and Jacobian. Their radial derivatives,
and those of the mass, lapse and scalar momentum slopes,
follow from ordinary pointwise differentiability of the
base physical m, χ, φ and φ_u. This supplies the compact
first-order weak-family second-radial condition without
assuming a further independent derivative profile.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open scoped Topology

theorem compactOriginalRadius_diff {R:ℝ→ℝ} {s u:ℝ} (up:0<u):
    DifferentiableAt ℝ (compactOriginalRadius R s) u:=
  legacyCompactInverseAreal_differentiable (R:=R s) up

theorem compactOriginalJacobian_diff {R:ℝ→ℝ} {s u:ℝ} (up:0<u) (Rp:0<R s):
    DifferentiableAt ℝ (compactOriginalJacobian R s) u:=
  ((differentiableAt_id.const_mul (-2)).div (compactOriginalRadius_diff up)
    (compactOriginalRadius_pos Rp up).ne')

theorem compactOriginalInverseJacobian_diff {R:ℝ→ℝ} {s u:ℝ} (up:0<u):
    DifferentiableAt ℝ (compactOriginalInverseJacobian R s) u:=
  (compactOriginalRadius_diff up).neg.div (differentiableAt_id.const_mul 2)
    (mul_ne_zero (by norm_num) up.ne')

theorem compactOriginalBlackening_diff {R:ℝ→ℝ} {m:ℝ→ℝ→ℝ} {s u:ℝ} (up:0<u) (Rp:0<R s)
    (M:DifferentiableAt ℝ (m s) u):
    DifferentiableAt ℝ (compactOriginalBlackening R m s) u:=
  (((compactOriginalRadius_diff up).pow 2).sub_const 1).sub
    ((M.const_mul 2).div (compactOriginalRadius_diff up) (compactOriginalRadius_pos Rp up).ne')

theorem compactOriginalMassSlope_diff {R:ℝ→ℝ} {m φ gφ:ℝ→ℝ→ℝ}
    {s u:ℝ} (γ h:ℝ) (up:0<u) (Rp:0<R s)
    (M:DifferentiableAt ℝ (m s) u) (V:DifferentiableAt ℝ (φ s) u)
    (G:DifferentiableAt ℝ (gφ s) u):
    DifferentiableAt ℝ (compactOriginalMassSlope γ h R m φ gφ s) u:=by
  have B:=compactOriginalBlackening_diff up Rp M
  have J:=compactOriginalJacobian_diff up Rp
  have K:=((B.mul ((G.mul J).pow 2)).div_const 2)
  have P: DifferentiableAt ℝ (fun x=>qBFPotential h (φ s x)) u:=
    (qBFPotential_to_force h _).differentiableAt.comp u V
  exact ((((compactOriginalRadius_diff up).pow 2).const_mul γ).mul (K.add P)).mul
    (compactOriginalInverseJacobian_diff up)

theorem compactOriginalLapseSlope_diff {R:ℝ→ℝ} {gφ:ℝ→ℝ→ℝ} {s u:ℝ}
    (γ:ℝ) (up:0<u) (Rp:0<R s) (G:DifferentiableAt ℝ (gφ s) u):
    DifferentiableAt ℝ (compactOriginalLapseSlope γ R gφ s) u:=
  ((((compactOriginalRadius_diff up).const_mul γ).neg).mul
    ((G.mul (compactOriginalJacobian_diff up Rp)).pow 2)).mul (compactOriginalInverseJacobian_diff up)

theorem compactOriginalMomentumSlope_diff {R:ℝ→ℝ} {χ φ:ℝ→ℝ→ℝ} {s u:ℝ}
    (h:ℝ) (up:0<u) (X:DifferentiableAt ℝ (χ s) u) (V:DifferentiableAt ℝ (φ s) u):
    DifferentiableAt ℝ (compactOriginalMomentumSlope h R χ φ s) u:=by
  have E: DifferentiableAt ℝ (fun x=>Real.exp (-(χ s x))) u:=X.neg.exp
  have B:DifferentiableAt ℝ (fun x=>qBFQuarticForce h (φ s x)) u:=
    (qBFForce_to_curvature h _).differentiableAt.comp u V
  exact ((E.mul ((compactOriginalRadius_diff up).pow 2)).mul B).mul (compactOriginalInverseJacobian_diff up)

#print axioms compactOriginalMassSlope_diff
#print axioms compactOriginalMomentumSlope_diff
end AdS4CFT3.Scalar.Thermal.Homogeneous
