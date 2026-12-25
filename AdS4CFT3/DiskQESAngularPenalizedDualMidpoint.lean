import AdS4CFT3.DiskQESAngularPenalizedPhysicalDualCost

/-!
# Exact penalty dual strong midpoint convexity and penalty monotonicity
The physical divergence residual is affine in the
actual measured two-component current. Its true
squared Hilbert norm penalty is midpoint convex.
Together with the strictly strongly convex physical
dual density this gives a λ-independent norm-squared
midpoint gap. As positive λ decreases, the genuine
divergence penalty increases. These facts control the
strong dual-current limit of quadratic regularization.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_physical_dual_balance_midpoint {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) (j k : DiskEnergyHilbert):
    physicalDualBalanceResidual H P F eps (physicalDualMidpoint j k)=
      (1/2:ℝ) • (physicalDualBalanceResidual H P F eps j+physicalDualBalanceResidual H P F eps k) := by
  apply Subtype.ext
  unfold physicalDualBalanceResidual physicalDualProjection physicalDualMidpoint
  change (periodicPhysicalClosure H P).starProjection ((1/2:ℝ) • (j+k))+
      eps • (periodicHeightForce H P F).1=
      (1/2:ℝ) • (((periodicPhysicalClosure H P).starProjection j+eps • (periodicHeightForce H P F).1)+
        ((periodicPhysicalClosure H P).starProjection k+eps • (periodicHeightForce H P F).1))
  rw [map_smul,map_add]
  module

theorem actual_penalized_dual_cost_midpoint_strong {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) {l : ℝ} (L : 0<l)
    {j k : DiskEnergyHilbert} (J : PhysicalDualCurrentAdmissible j) (K : PhysicalDualCurrentAdmissible k):
    penalizedPhysicalDualCost H P F eps l (physicalDualMidpoint j k)+‖j-k‖^2/8≤
      (penalizedPhysicalDualCost H P F eps l j+penalizedPhysicalDualCost H P F eps l k)/2 := by
  have A:=actual_weak_dual_midpoint_strong_convexity J K
  have B:=actual_physical_midpoint_norm_identity H P (physicalDualBalanceResidual H P F eps j)
    (physicalDualBalanceResidual H P F eps k)
  have C:‖(1/2:ℝ) • (physicalDualBalanceResidual H P F eps j+physicalDualBalanceResidual H P F eps k)‖^2≤
      (‖physicalDualBalanceResidual H P F eps j‖^2+‖physicalDualBalanceResidual H P F eps k‖^2)/2:=by
    nlinarith only [B,sq_nonneg ‖physicalDualBalanceResidual H P F eps j-physicalDualBalanceResidual H P F eps k‖]
  have D:=div_le_div_of_nonneg_right C (show 0≤2*l by positivity)
  have D0:‖(1/2:ℝ) • (physicalDualBalanceResidual H P F eps j+physicalDualBalanceResidual H P F eps k)‖^2/(2*l)≤
      (‖physicalDualBalanceResidual H P F eps j‖^2/(2*l)+‖physicalDualBalanceResidual H P F eps k‖^2/(2*l))/2:=
    D.trans_eq (by ring)
  unfold penalizedPhysicalDualCost
  rw [actual_physical_dual_balance_midpoint]
  linarith only [A,D0]

theorem actual_penalized_dual_cost_antitone_regularizer {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) {l m : ℝ} (M : 0<m) (T : m≤l)
    (j : DiskEnergyHilbert):
    penalizedPhysicalDualCost H P F eps l j≤penalizedPhysicalDualCost H P F eps m j := by
  unfold penalizedPhysicalDualCost
  exact add_le_add_right (div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (by norm_num) M)
    (mul_le_mul_of_nonneg_left T (by norm_num))) _

theorem actual_penalized_dual_cost_of_feasible {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps l : ℝ) (j : DiskEnergyHilbert)
    (J : PhysicalAffineQESDualCertificate H P F eps j):
    penalizedPhysicalDualCost H P F eps l j=actualWeakAreaDualCost j := by
  have B:=((actual_physical_dual_certificate_iff_balance_zero H P F eps j).mp J).2
  unfold penalizedPhysicalDualCost
  rw [B,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),zero_div,add_zero]

#print axioms actual_penalized_dual_cost_midpoint_strong
end AdS4CFT3.DiskQES.Angular
