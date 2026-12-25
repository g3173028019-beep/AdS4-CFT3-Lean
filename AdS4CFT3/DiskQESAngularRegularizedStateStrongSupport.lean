import AdS4CFT3.DiskQESAngularRegularizedPrimalStationarity
import AdS4CFT3.DiskQESAngularExactPrimalStateEntropyEnvelope

/-!
# True global strong support and state stability of the regularized physical QES
For any actual affine force and positive λ, the
genuine complete regularized stationary gradient
supports its regularized entropy globally with exact
deficit at least λ‖v−u‖²/2. Only the added physical
quadratic regularizer provides this coercivity;
the square-root area uses its proven global
nonquadratic support. Comparing two independently
specified forces then yields an unconditional
regularized gradient stability bound ε‖F−G‖/λ
for ε>0, independent of solution scaled slopes.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_regularized_primal_stationary_test_work {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps l : ℝ) (u v : periodicPhysicalClosure H P)
    (U : regularizedPhysicalPrimalResidual H P F eps l u=0):
    actualWeakAreaDirectionalVariation u.1 v.1+eps*inner ℝ F (periodicHeightOperator H P v)+
      l*inner ℝ u v=0 := by
  have A:inner ℝ (regularizedPhysicalPrimalResidual H P F eps l u) v=0:=by rw [U,inner_zero_left]
  unfold regularizedPhysicalPrimalResidual at A
  rw [inner_add_left,inner_add_left,real_inner_smul_left (periodicHeightForce H P F) v eps,
    real_inner_smul_left u v l,actual_exact_periodic_area_force_pair,periodic_height_force_pair] at A
  exact A

theorem actual_regularized_primal_stationary_strong_support {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) {l : ℝ} (L : 0<l)
    (u v : periodicPhysicalClosure H P) (U : regularizedPhysicalPrimalResidual H P F eps l u=0):
    l*‖v-u‖^2/2≤regularizedPhysicalAffinePrimal H P F eps l v-regularizedPhysicalAffinePrimal H P F eps l u := by
  have A:=actual_weak_area_supporting_inequality u.1 v.1
  have B:=actual_regularized_primal_stationary_test_work H P F eps l u (v-u) U
  rw [map_sub,inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq] at B
  have C:=norm_sub_sq_real v u
  rw [real_inner_comm u v] at C
  have D:=congrArg (fun z=>l*z) C
  unfold regularizedPhysicalAffinePrimal physicalUnnormalizedAffineEntropy
  change actualWeakAreaDirectionalVariation u.1 (v.1-u.1)+eps*(inner ℝ F (periodicHeightOperator H P v)-
    inner ℝ F (periodicHeightOperator H P u))+l*(inner ℝ u v-‖u‖^2)=0 at B
  linarith only [A,B,D]

theorem actual_regularized_qes_state_gradient_lipschitz {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F G : DiskGradientL2) {eps l : ℝ} (E : 0<eps) (L : 0<l)
    (u v : periodicPhysicalClosure H P)
    (U : regularizedPhysicalPrimalResidual H P F eps l u=0)
    (V : regularizedPhysicalPrimalResidual H P G eps l v=0):
    ‖v-u‖≤eps*‖G-F‖/l := by
  have A:=actual_regularized_primal_stationary_strong_support H P F eps L u v U
  have B:=actual_regularized_primal_stationary_strong_support H P G eps L v u V
  rw [norm_sub_rev u v] at B
  unfold regularizedPhysicalAffinePrimal physicalUnnormalizedAffineEntropy at A B
  have C:l*‖v-u‖^2≤eps*inner ℝ (F-G) (periodicHeightOperator H P (v-u)):=by
    rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right]
    linarith only [A,B]
  have D:=real_inner_le_norm (F-G) (periodicHeightOperator H P (v-u))
  have T:=mul_le_mul_of_nonneg_left (periodic_height_operator_norm_bound H P (v-u)) (norm_nonneg (F-G))
  have K:=C.trans (mul_le_mul_of_nonneg_left (D.trans T) E.le)
  rw [norm_sub_rev F G] at K
  by_cases Z:‖v-u‖=0
  · rw [Z];positivity
  · have Z0:0<‖v-u‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm Z)
    have A0:(l*‖v-u‖)*‖v-u‖≤(eps*‖G-F‖)*‖v-u‖:=by nlinarith only [K]
    have B0:=le_of_mul_le_mul_right A0 Z0
    exact (le_div_iff₀ L).mpr (by simpa only [mul_comm l] using B0)

#print axioms actual_regularized_qes_state_gradient_lipschitz
end AdS4CFT3.DiskQES.Angular
