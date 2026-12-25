import AdS4CFT3.DiskQESAngularPrimalAttainmentRegularizationNormBound

/-!
# Exact inter-regularizer primal energy-distance estimate
Comparing the true minimizing inequalities at λ_m≥λ_n
and using the stronger λ_m midpoint gap yields
‖u_m−u_n‖²≤2(‖u_n‖²−‖u_m‖²).
Thus bounded physical quadratic gradient energy alone
forces the actual regularized primal shapes to be
strongly Cauchy, independent of dual pointwise
non-saturation. This identifies the actual primal
a priori energy bound needed for complete weak
attainment, rather than a global uniform slope bound.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_regularized_primal_inter_scale_distance {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    {m n : ℕ} (N : m≤n):
    ‖actualRegularizedPrimalSequence H P F eps m-actualRegularizedPrimalSequence H P F eps n‖^2≤
      2*(‖actualRegularizedPrimalSequence H P F eps n‖^2-‖actualRegularizedPrimalSequence H P F eps m‖^2) := by
  let u:=actualRegularizedPrimalSequence H P F eps m
  let v:=actualRegularizedPrimalSequence H P F eps n
  let l:=vanishingPrimalRegularizer m
  let q:=vanishingPrimalRegularizer n
  have L:0<l:=vanishing_primal_regularizer_pos m
  have Q:0<q:=vanishing_primal_regularizer_pos n
  have A:=actual_regularized_physical_primal_midpoint_strong H P F eps L u v
  have B:=actual_regularized_primal_sequence_minimum H P F eps m ((1/2:ℝ) • (u+v))
  have C:l*‖u-v‖^2/8≤(regularizedPhysicalAffinePrimal H P F eps l v-regularizedPhysicalAffinePrimal H P F eps l u)/2:=by
    change regularizedPhysicalAffinePrimal H P F eps l u≤regularizedPhysicalAffinePrimal H P F eps l ((1/2:ℝ) • (u+v)) at B
    linarith only [A,B]
  have D:=actual_regularized_primal_sequence_minimum H P F eps n u
  change regularizedPhysicalAffinePrimal H P F eps q v≤regularizedPhysicalAffinePrimal H P F eps q u at D
  unfold regularizedPhysicalAffinePrimal at C D
  have K:l*‖u-v‖^2≤2*(l-q)*(‖v‖^2-‖u‖^2):=by linarith only [C,D]
  have F0:0≤‖v‖^2-‖u‖^2:=sub_nonneg.mpr (actual_regularized_primal_sequence_norm_square_monotone H P F eps N)
  have R:2*(l-q)*(‖v‖^2-‖u‖^2)≤l*(2*(‖v‖^2-‖u‖^2)):=by nlinarith only [mul_nonneg Q.le F0]
  exact le_of_mul_le_mul_left (K.trans R) L

theorem actual_regularized_primal_cauchy_of_energy_bound {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (B : BddAbove (range (fun n=>‖actualRegularizedPrimalSequence H P F eps n‖^2))):
    CauchySeq (actualRegularizedPrimalSequence H P F eps) := by
  let f:=fun n=>‖actualRegularizedPrimalSequence H P F eps n‖^2
  let v:=actualRegularizedPrimalSequence H P F eps
  have M:Monotone f:=actual_regularized_primal_sequence_norm_square_monotone H P F eps
  have A:=tendsto_atTop_ciSup M B
  have C:=A.cauchySeq
  rw [Metric.cauchySeq_iff] at C ⊢
  intro η η0
  obtain ⟨N,HN⟩:=C (η^2/2) (by positivity)
  refine ⟨N,?_⟩
  intro m M0 n N0
  wlog O:m≤n generalizing m n
  · rw [dist_comm]
    exact this n N0 m M0 (le_of_not_ge O)
  have D:=HN n N0 m M0
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (M O))] at D
  have E0:=actual_regularized_primal_inter_scale_distance H P F eps O
  change ‖v m-v n‖^2≤2*(f n-f m) at E0
  have R:‖v m-v n‖^2<η^2:=by linarith only [D,E0]
  rw [dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) η0.le).mp R

#print axioms actual_regularized_primal_inter_scale_distance
#print axioms actual_regularized_primal_cauchy_of_energy_bound
end AdS4CFT3.DiskQES.Angular
