import AdS4CFT3.DiskQESAngularRegularizedPrimalInterScaleDistance
import AdS4CFT3.DiskQESAngularPrimalAttainmentStrongRegularizationLimit

/-!
# Exact primal attainment iff the genuine regularized physical energy norm stays bounded
The actual inter-scale distance estimate proves strong
Cauchy convergence whenever the regularized physical
gradient norm is bounded. Genuine area/height continuity
and the minimizing inequalities then give a full
unregularized physical global minimum, whose exact
affine QES residual vanishes. Conversely an attained
exact QES bounds all regularized energy norms.
If none is attained, the monotone norm sequence
diverges to infinity. This precisely separates finite
entropy infimum from actual physical-gradient
attainment, without a fictitious uniform slope bound.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_unnormalized_affine_entropy_continuous {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ):
    Continuous (physicalUnnormalizedAffineEntropy H P F eps) := by
  unfold physicalUnnormalizedAffineEntropy
  exact (weak_physical_area_continuity.comp continuous_subtype_val).add
    ((continuous_const.inner (periodicHeightOperator H P).continuous).const_mul eps)

theorem actual_regularized_primal_strong_limit_original_minimum {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    {u : periodicPhysicalClosure H P} (L : Tendsto (actualRegularizedPrimalSequence H P F eps) atTop (𝓝 u)):
    ∀v:periodicPhysicalClosure H P,
      physicalUnnormalizedAffineEntropy H P F eps u≤physicalUnnormalizedAffineEntropy H P F eps v := by
  intro v
  let f:=physicalUnnormalizedAffineEntropy H P F eps
  have A:Tendsto (fun n=>f (actualRegularizedPrimalSequence H P F eps n)) atTop (𝓝 (f u)):=
    (actual_unnormalized_affine_entropy_continuous H P F eps).continuousAt.tendsto.comp L
  have B:Tendsto (fun n=>f v+vanishingPrimalRegularizer n*‖v‖^2/2) atTop (𝓝 (f v)):=by
    simpa only [zero_mul,zero_div,add_zero] using ((vanishing_primal_regularizer_limit.mul_const (‖v‖^2)).div_const 2).const_add (f v)
  have C:∀n,f (actualRegularizedPrimalSequence H P F eps n)≤f v+vanishingPrimalRegularizer n*‖v‖^2/2:=by
    intro n
    have D:=actual_regularized_primal_sequence_minimum H P F eps n v
    change f (actualRegularizedPrimalSequence H P F eps n)+vanishingPrimalRegularizer n*‖actualRegularizedPrimalSequence H P F eps n‖^2/2≤
      f v+vanishingPrimalRegularizer n*‖v‖^2/2 at D
    have Z:0≤vanishingPrimalRegularizer n*‖actualRegularizedPrimalSequence H P F eps n‖^2/2:=
      div_nonneg (mul_nonneg (vanishing_primal_regularizer_pos n).le (sq_nonneg _)) (by norm_num)
    linarith only [D,Z]
  exact le_of_tendsto_of_tendsto A B (Eventually.of_forall C)

theorem actual_unnormalized_affine_minimum_is_exact_qes {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (u : periodicPhysicalClosure H P)
    (U : ∀v,physicalUnnormalizedAffineEntropy H P F eps u≤physicalUnnormalizedAffineEntropy H P F eps v):
    exactPeriodicQESResidual H P u F eps=0 := by
  have M:∀v,regularizedPhysicalAffinePrimal H P F eps 0 u≤regularizedPhysicalAffinePrimal H P F eps 0 v:=by
    intro v
    simpa only [regularizedPhysicalAffinePrimal,zero_mul,zero_div,add_zero] using U v
  have R:=actual_regularized_physical_primal_minimum_residual H P F eps 0 u M
  unfold regularizedPhysicalPrimalResidual at R
  rw [zero_smul,add_zero] at R
  have S:=congrArg (fun w:periodicPhysicalClosure H P=>eps⁻¹ • w) R
  rw [smul_add,smul_smul,inv_mul_cancel₀ E.ne',one_smul,smul_zero] at S
  exact S

theorem actual_primal_attainment_iff_bounded_regularized_energy {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) {eps : ℝ} (E : 0<eps):
    (∃u:periodicPhysicalClosure H P,exactPeriodicQESResidual H P u F eps=0)↔
      BddAbove (range (fun n=>‖actualRegularizedPrimalSequence H P F eps n‖^2)) := by
  constructor
  · rintro ⟨u,Q⟩
    refine ⟨‖u‖^2,?_⟩
    rintro _ ⟨n,rfl⟩
    exact actual_regularized_primal_norm_le_exact_qes H P F E u Q n
  · intro B
    obtain ⟨u,U⟩:=cauchySeq_tendsto_of_complete (actual_regularized_primal_cauchy_of_energy_bound H P F eps B)
    exact ⟨u,actual_unnormalized_affine_minimum_is_exact_qes H P F E u
      (actual_regularized_primal_strong_limit_original_minimum H P F eps U)⟩

theorem actual_no_primal_qes_regularized_energy_diverges {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (N : ¬∃u:periodicPhysicalClosure H P,exactPeriodicQESResidual H P u F eps=0):
    Tendsto (fun n=>‖actualRegularizedPrimalSequence H P F eps n‖^2) atTop atTop :=
  tendsto_atTop_atTop_of_monotone' (actual_regularized_primal_sequence_norm_square_monotone H P F eps)
    (fun B=>N ((actual_primal_attainment_iff_bounded_regularized_energy H P F E).mpr B))

#print axioms actual_primal_attainment_iff_bounded_regularized_energy
#print axioms actual_no_primal_qes_regularized_energy_diverges
end AdS4CFT3.DiskQES.Angular
