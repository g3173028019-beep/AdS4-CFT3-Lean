import AdS4CFT3.DiskQESAngularBoundedLinearResponseEntropyError

/-!
# Actual optimal measured current approaches linear physical response with a quantitative rate

The exact weak divergence balance fixes the component
of every feasible current along the completed physical
height adjoint. The actual Hilbert square identity
then measures its difference from the ε-scaled linear
current. For bounded scaled linear response, the
previous exact nonlinear cost comparison implies
  ‖j*_ε−ε j_linear‖²≤ε⁴ M ‖j_linear‖² .
Thus the normalized full optimal dual current divided
by ε converges strongly to the true linear current,
even if the original nonlinear primal is not known
to attain its infimum.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_feasible_current_linear_difference_square {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2)
    (eps : ℝ) (k : DiskEnergyHilbert)
    (K : PhysicalAffineQESDualCertificate H P F eps k):
    ‖k-eps • physicalLinearAffineCurrent H P F‖^2=
      ‖k‖^2-eps^2*‖periodicHeightForce H P F‖^2 := by
  let q:=periodicHeightForce H P F
  have A:=K.2 q
  have B:=periodic_height_force_pair H P F q
  change inner ℝ q q=_ at B
  rw [real_inner_self_eq_norm_sq] at B
  rw [←B] at A
  have C:inner ℝ k q.1= -eps*‖q‖^2:=by linarith only [A]
  unfold physicalLinearAffineCurrent
  change ‖k-eps • (-q.1)‖^2=‖k‖^2-eps^2*‖q‖^2
  rw [smul_neg,sub_neg_eq_add,norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,C]
  rw [show ‖q.1‖=‖q‖ from rfl]
  ring

theorem actual_bounded_linear_optimal_current_error {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2)
    {eps M : ℝ} (E : 0<eps)
    (B : physicalLinearCurrentScaledBound (physicalLinearAffineCurrent H P F) M) (D : eps^2*M≤1)
    (k : DiskEnergyHilbert) (K : PhysicalAffineQESDualCertificate H P F eps k)
    (L : ∀j,PhysicalAffineQESDualCertificate H P F eps j→actualWeakAreaDualCost k≤actualWeakAreaDualCost j):
    ‖k-eps • physicalLinearAffineCurrent H P F‖^2≤
      eps^4*M*‖periodicHeightForce H P F‖^2 := by
  let q:=periodicHeightForce H P F
  let j:=physicalLinearAffineCurrent H P F
  have J:=actual_linear_affine_current_certificate H P F B D
  have U:=actual_scaled_bounded_linear_cost_upper B D
  have N:‖j‖=‖q‖:=norm_neg _
  change actualWeakAreaDualCost (eps • j)≤eps^2*(1+eps^2*M)*‖j‖^2/2 at U
  rw [N] at U
  have W:‖k‖^2/2≤eps^2*(1+eps^2*M)*‖q‖^2/2:=
    (actual_weak_dual_cost_quadratic_lower k K.1).trans ((L _ J).trans U)
  rw [actual_feasible_current_linear_difference_square H P F eps k K]
  change ‖k‖^2-eps^2*‖q‖^2≤eps^4*M*‖q‖^2
  nlinarith only [W]

theorem actual_bounded_linear_optimal_rescaled_current_error {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2)
    {eps M : ℝ} (E : 0<eps)
    (B : physicalLinearCurrentScaledBound (physicalLinearAffineCurrent H P F) M) (D : eps^2*M≤1)
    (k : DiskEnergyHilbert) (K : PhysicalAffineQESDualCertificate H P F eps k)
    (L : ∀j,PhysicalAffineQESDualCertificate H P F eps j→actualWeakAreaDualCost k≤actualWeakAreaDualCost j):
    ‖eps⁻¹ • k-physicalLinearAffineCurrent H P F‖^2≤eps^2*M*‖periodicHeightForce H P F‖^2 := by
  let j:=physicalLinearAffineCurrent H P F
  have R:eps⁻¹ • (k-eps • j)=eps⁻¹ • k-j:=by
    rw [smul_sub,smul_smul,inv_mul_cancel₀ E.ne',one_smul]
  rw [←R,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr E.le)] 
  have A:=actual_bounded_linear_optimal_current_error H P F E B D k K L
  change ‖k-eps • j‖^2≤eps^4*M*‖periodicHeightForce H P F‖^2 at A
  change (eps⁻¹*‖k-eps • j‖)^2≤_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left A (sq_nonneg _)).trans_eq (by field_simp [E.ne'])

#print axioms actual_bounded_linear_optimal_rescaled_current_error
end AdS4CFT3.DiskQES.Angular
