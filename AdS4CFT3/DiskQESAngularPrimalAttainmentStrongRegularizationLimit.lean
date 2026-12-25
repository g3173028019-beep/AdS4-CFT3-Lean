import AdS4CFT3.DiskQESAngularWeakEnergyNormFatou

/-!
# Strong convergence of actual regularized physical gradients when an exact primal exists
The exact attained affine QES bounds the norm of every
regularized minimizer. These norms are monotone as λ
decreases, hence converge. The actual normalized currents
have an AE subsequence and their exact inverse recovers
the attained primal. The genuine squared-norm Fatou
inequality gives the reverse norm bound, so the limit
norm equals the attained primal norm. The exact
midpoint distance estimate then forces strong energy
convergence of the entire regularized primal sequence.
This is conditional on actual primal attainment.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_regularized_primal_attained_norm_limit {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (u : periodicPhysicalClosure H P) (Q : exactPeriodicQESResidual H P u F eps=0):
    Tendsto (fun n=>‖actualRegularizedPrimalSequence H P F eps n‖^2) atTop (𝓝 (‖u‖^2)) := by
  let f:=fun n=>‖actualRegularizedPrimalSequence H P F eps n‖^2
  let c:=⨆ n,f n
  have M:Monotone f:=actual_regularized_primal_sequence_norm_square_monotone H P F eps
  have B:BddAbove (range f):=by
    refine ⟨‖u‖^2,?_⟩
    rintro _ ⟨n,rfl⟩
    exact actual_regularized_primal_norm_le_exact_qes H P F E u Q n
  have L:Tendsto f atTop (𝓝 c):=tendsto_atTop_ciSup M B
  have C:c≤‖u‖^2:=ciSup_le (actual_regularized_primal_norm_le_exact_qes H P F E u Q)
  obtain ⟨r,R,A⟩:=actual_regularized_primal_inverse_ae_subsequence H P F E u Q
  have T:Tendsto (fun n=>‖(actualRegularizedPrimalSequence H P F eps (r n)).1‖^2) atTop (𝓝 c):=
    L.comp R.tendsto_atTop
  have U:‖u.1‖^2≤c:=actual_weak_energy_norm_fatou_of_ae_limit A T
  change ‖u‖^2≤c at U
  have Z:c=‖u‖^2:=le_antisymm C U
  rwa [Z] at L

theorem actual_regularized_primal_strong_convergence_to_attained_qes {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (u : periodicPhysicalClosure H P) (Q : exactPeriodicQESResidual H P u F eps=0):
    Tendsto (actualRegularizedPrimalSequence H P F eps) atTop (𝓝 u) := by
  let v:=actualRegularizedPrimalSequence H P F eps
  have A:=actual_regularized_primal_attained_norm_limit H P F E u Q
  have K:Tendsto (fun n=>‖u‖^2-‖v n‖^2) atTop (𝓝 (‖u‖^2-‖u‖^2)):=tendsto_const_nhds.sub A
  rw [sub_self] at K
  have B:Tendsto (fun n=>2*(‖u‖^2-‖v n‖^2)) atTop (𝓝 (0:ℝ)):=by
    simpa only [mul_zero] using K.const_mul 2
  have C:Tendsto (fun n=>‖v n-u‖^2) atTop (𝓝 (0:ℝ)):=
    squeeze_zero' (Eventually.of_forall fun n=>sq_nonneg _) (Eventually.of_forall
      (actual_regularized_primal_distance_to_exact_qes H P F E u Q)) B
  have D:Tendsto (fun n=>sqrt (‖v n-u‖^2)) atTop (𝓝 (sqrt 0)):=continuous_sqrt.continuousAt.tendsto.comp C
  rw [sqrt_zero] at D
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact D.congr (fun n=>sqrt_sq (norm_nonneg _))

#print axioms actual_regularized_primal_strong_convergence_to_attained_qes
end AdS4CFT3.DiskQES.Angular
