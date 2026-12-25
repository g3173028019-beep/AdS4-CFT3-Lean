import AdS4CFT3.DiskQESAngularPhysicalDualBalanceResidual

/-!
# Exact penalty primal/dual inequality with physical divergence mismatch
The regularized primal is dual to the true square-root
current cost plus the quadratic penalty
‖Pj+εH*F‖²/(2λ). Completing the genuine Hilbert square
gives primal + penalized dual ≥0 for every admissible
current and every physical weak gradient. A regularized
stationary primal has true normalized current and
balance −λu, so both inequalities become exact equality.
This is not a formal Legendre approximation.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def penalizedPhysicalDualCost {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps l : ℝ) (j : DiskEnergyHilbert):ℝ:=
  actualWeakAreaDualCost j+‖physicalDualBalanceResidual H P F eps j‖^2/(2*l)

theorem actual_physical_dual_penalty_nonneg {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) {l : ℝ} (L : 0<l)
    (j : DiskEnergyHilbert) (J : PhysicalDualCurrentAdmissible j):
    0≤penalizedPhysicalDualCost H P F eps l j:=add_nonneg (actual_weak_dual_cost_nonneg j J) (by positivity)

theorem actual_physical_primal_dual_square {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {l : ℝ} (L : 0<l) (u r : periodicPhysicalClosure H P):
    inner ℝ r u+l*‖u‖^2/2+‖r‖^2/(2*l)=‖r+l • u‖^2/(2*l) := by
  rw [norm_add_sq_real,real_inner_smul_right r u l,norm_smul,Real.norm_eq_abs,abs_of_pos L,mul_pow]
  field_simp [L.ne']
  ring

theorem actual_regularized_primal_penalized_dual_weak_duality {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) {l : ℝ} (L : 0<l)
    (u : periodicPhysicalClosure H P) (j : DiskEnergyHilbert) (J : PhysicalDualCurrentAdmissible j):
    -regularizedPhysicalAffinePrimal H P F eps l u≤penalizedPhysicalDualCost H P F eps l j := by
  let r:=physicalDualBalanceResidual H P F eps j
  have A:=actual_weak_area_fenchel_inequality j u.1 J
  have B:=actual_physical_dual_balance_pair H P F eps j u
  have Q:=actual_physical_primal_dual_square H P L u r
  have K:0≤‖r+l • u‖^2/(2*l):=by positivity
  unfold regularizedPhysicalAffinePrimal physicalUnnormalizedAffineEntropy penalizedPhysicalDualCost
  change _≤actualWeakAreaDualCost j+‖r‖^2/(2*l)
  linarith only [A,B,Q,K]

theorem actual_regularized_primal_penalized_dual_equality {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) {l : ℝ} (L : 0<l)
    (u : periodicPhysicalClosure H P) (U : regularizedPhysicalPrimalResidual H P F eps l u=0):
    -regularizedPhysicalAffinePrimal H P F eps l u=penalizedPhysicalDualCost H P F eps l (exactWeakAreaForceVector u.1) := by
  let j:=exactWeakAreaForceVector u.1
  let r:=physicalDualBalanceResidual H P F eps j
  have A:=actual_weak_area_fenchel_equality u.1
  have B:=actual_physical_dual_balance_pair H P F eps j u
  have Q:=actual_physical_primal_dual_square H P L u r
  have Z:r+l • u=0:=by
    change physicalDualBalanceResidual H P F eps (exactWeakAreaForceVector u.1)+l • u=0
    rw [actual_regularized_primal_dual_balance_defect H P F eps l u U,neg_add_cancel]
  rw [Z,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),zero_div] at Q
  unfold regularizedPhysicalAffinePrimal physicalUnnormalizedAffineEntropy penalizedPhysicalDualCost
  change _=actualWeakAreaDualCost j+‖r‖^2/(2*l)
  linarith only [A,B,Q]

theorem actual_regularized_primal_current_minimizes_penalized_dual {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) {l : ℝ} (L : 0<l)
    (u : periodicPhysicalClosure H P) (U : regularizedPhysicalPrimalResidual H P F eps l u=0):
    let j:=exactWeakAreaForceVector u.1
    PhysicalDualCurrentAdmissible j ∧
    ∀k,PhysicalDualCurrentAdmissible k→penalizedPhysicalDualCost H P F eps l j≤penalizedPhysicalDualCost H P F eps l k := by
  dsimp only
  refine ⟨actual_weak_area_force_vector_admissible u.1,?_⟩
  intro k K
  rw [←actual_regularized_primal_penalized_dual_equality H P F eps L u U]
  exact actual_regularized_primal_penalized_dual_weak_duality H P F eps L u k K

#print axioms actual_regularized_primal_penalized_dual_equality
#print axioms actual_regularized_primal_current_minimizes_penalized_dual
end AdS4CFT3.DiskQES.Angular
