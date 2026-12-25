import AdS4CFT3.DiskQESAngularSupercriticalConstantRadialRunaway

/-!
# Critical state: exact cancellation of diverging physical area and affine state work

If the optimal measured dual has positive gap AE but
infinite inverse area, then every subsequence of actual
vanishing-regularizer primal solutions with bounded
physical area would contradict the normalized-current
strong limit and the true inverse-area Fatou theorem.
Hence their physical area grows to +∞. Yet their
original total unnormalized affine entropy tends to
the finite exact dual value; the prescribed affine
state work must diverge to −∞. The constant-source
critical point realizes this behavior even though
arbitrary nonaxisymmetric finite-energy shapes were
permitted in the physical weak minimization.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_nonintegrable_optimal_inverse_area_regularized_area_diverges {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (j : DiskEnergyHilbert) (J : PhysicalAffineQESDualCertificate H P F eps j)
    (M : ∀k,PhysicalAffineQESDualCertificate H P F eps k→actualWeakAreaDualCost j≤actualWeakAreaDualCost k)
    (G : ∀ᵐx ∂diskMeasure,0<actualWeakDualGap j x)
    (N : ¬Integrable (actualDualInverseAreaDensity j) diskMeasure):
    Tendsto (fun n=>weakPhysicalAreaDefect (actualRegularizedPrimalSequence H P F eps n).1) atTop atTop := by
  let u:=fun n=>(actualRegularizedPrimalSequence H P F eps n).1
  have L:Tendsto (fun n=>exactWeakAreaForceVector (u n)) atTop (𝓝 j):=
    (actual_penalized_dual_currents_converge_optimal H P F eps j J M).1
  apply tendsto_atTop.mpr
  intro b
  by_contra A
  have Q:∃ᶠn:ℕ in atTop,weakPhysicalAreaDefect (u n)<b:=by
    unfold Filter.Frequently
    exact fun C=>A (C.mono fun _ Z=>not_lt.mp Z)
  obtain ⟨r,R,B⟩:=exists_seq_forall_of_frequently Q
  have V:Tendsto (fun n=>exactWeakAreaForceVector (u (r n))) atTop (𝓝 j):=L.comp R
  exact N (actual_dual_inverse_area_fatou_of_normalized_sequence V G fun n=>(B n).le).1

theorem actual_nonintegrable_optimal_inverse_area_state_work_diverges {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (j : DiskEnergyHilbert) (J : PhysicalAffineQESDualCertificate H P F eps j)
    (M : ∀k,PhysicalAffineQESDualCertificate H P F eps k→actualWeakAreaDualCost j≤actualWeakAreaDualCost k)
    (G : ∀ᵐx ∂diskMeasure,0<actualWeakDualGap j x)
    (N : ¬Integrable (actualDualInverseAreaDensity j) diskMeasure):
    Tendsto (fun n=>inner ℝ F (periodicHeightOperator H P (actualRegularizedPrimalSequence H P F eps n)))
      atTop atBot := by
  let u:=actualRegularizedPrimalSequence H P F eps
  let c:=actualWeakAreaDualCost j
  have L:=actual_original_affine_primal_minimizing_sequence_limit H P F eps j J M
  have B:∀ᶠn in atTop,physicalUnnormalizedAffineEntropy H P F eps (u n)< -c+1:=
    (tendsto_order.mp L).2 _ (by unfold c;linarith)
  have V:=actual_nonintegrable_optimal_inverse_area_regularized_area_diverges H P F eps j J M G N
  apply tendsto_atBot.mpr
  intro b
  filter_upwards [B,tendsto_atTop.mp V (-c+1-eps*b)] with n X Y
  change -c+1-eps*b≤weakPhysicalAreaDefect (u n).1 at Y
  unfold physicalUnnormalizedAffineEntropy at X
  change weakPhysicalAreaDefect (u n).1+eps*inner ℝ F (periodicHeightOperator H P (u n))< -c+1 at X
  apply le_of_mul_le_mul_left _ E
  nlinarith only [X,Y]

theorem actual_critical_constant_radial_gap_positive_ae {eps M : ℝ}
    (A : (eps*M)^2*constantRadialPeakCapacity=1):
    ∀ᵐx ∂diskMeasure,0<actualWeakDualGap (generalRadialNaturalCurrent (prescribed_constant_radial_source M) eps) x := by
  have B:∀ᵐx:ℝ×ℝ ∂diskMeasure,x.1≠constantRadialPeakDepth:=by
    unfold diskMeasure
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_const).compl).mpr
    filter_upwards [(volume.restrict (Ioo (0:ℝ) 1)).ae_ne constantRadialPeakDepth] with t T
    exact ae_of_all _ fun _=>T
  filter_upwards [B,ae_actual_depth,general_radial_natural_current_gap (prescribed_constant_radial_source M) eps] with x N X R
  rw [R]
  exact critical_constant_radial_gap_positive_off_peak A X N

theorem actual_critical_constant_radial_area_state_cancellation {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) {eps M : ℝ} (E : 0<eps)
    (A : (eps*M)^2*constantRadialPeakCapacity=1):
    let F:=generalRadialDiskForce (prescribed_constant_radial_source M)
    let u:=actualRegularizedPrimalSequence H P F eps
    Tendsto (fun n=>weakPhysicalAreaDefect (u n).1) atTop atTop ∧
    Tendsto (fun n=>inner ℝ F (periodicHeightOperator H P (u n))) atTop atBot ∧
    Tendsto (fun n=>physicalUnnormalizedAffineEntropy H P F eps (u n)) atTop
      (𝓝 (-actualWeakAreaDualCost (generalRadialNaturalCurrent (prescribed_constant_radial_source M) eps))) := by
  let S:=prescribed_constant_radial_source M
  let F:=generalRadialDiskForce S
  let j:=generalRadialNaturalCurrent S eps
  have G:∀t∈Ioo (0:ℝ) 1,0≤exactRadialCurrentGap t (radialAffineStateCurrent eps (fun _=>M) t):=
    fun _ T=>actual_constant_radial_critical_gap_nonneg A.le T
  have J:=general_radial_current_certificate H P S eps G
  have M0:=actual_general_radial_nonsupercritical_dual_optimal H P S E G
  have G0:=actual_critical_constant_radial_gap_positive_ae A
  have N:=actual_critical_radial_inverse_area_nonintegrable A
  exact ⟨actual_nonintegrable_optimal_inverse_area_regularized_area_diverges H P F eps j J M0 G0 N,
    actual_nonintegrable_optimal_inverse_area_state_work_diverges H P F E j J M0 G0 N,
    actual_original_affine_primal_minimizing_sequence_limit H P F eps j J M0⟩

#print axioms actual_critical_constant_radial_area_state_cancellation
end AdS4CFT3.DiskQES.Angular
