import AdS4CFT3.DiskQESAngularStrictFeasibleDualOptimalGap

/-!
# The independently prescribed strict-small dipole has an actual optimal current with positive gap AE
For F=αb(t)cosφ the explicit pure-angular comparison
current has scaled physical saturation ≤(4/27)(εα)².
Hence strict inequality gives a genuine uniform gap
for that feasible comparison. The actual unique dual
optimum then has positive gap almost everywhere by
the strict blending theorem. Its inverse exists
pointwise AE, but neither its L² norm nor physical
gradient closure is asserted from this alone.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem actual_dipole_current_quantitative_saturation {β : ℝ} (t : ℝ) (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    t^2*((compactDipoleDualRadialCurrent t φ)^2/radialWeight t+
      (compactDipoleDualAngularCurrent β t φ)^2/angularWeight t)≤(4/27)*β^2 := by
  have U:=compact_dipole_dual_angular_current_abs_bound β t φ
  have V:(compactDipoleDualAngularCurrent β t φ)^2≤β^2:=by
    have N:=pow_le_pow_left₀ (abs_nonneg _) U 2
    rwa [sq_abs,sq_abs] at N
  have ⟨A,C⟩:=actual_angular_dual_weight_sharp_bound T
  have E:t^2*((compactDipoleDualRadialCurrent t φ)^2/radialWeight t+
      (compactDipoleDualAngularCurrent β t φ)^2/angularWeight t)=
      (t^4*ang t)*(compactDipoleDualAngularCurrent β t φ)^2:=by
    unfold compactDipoleDualRadialCurrent angularWeight
    simp only [zero_pow (by norm_num : (2:ℕ)≠0),zero_div,zero_add,div_div_eq_mul_div,div_one]
    ring
  rw [E]
  exact (mul_le_mul_of_nonneg_left V A).trans (mul_le_mul_of_nonneg_right C (sq_nonneg _))

theorem actual_dipole_dual_comparison_gap (β : ℝ):
    ∀ᵐx ∂diskMeasure,1-(4/27)*β^2≤
      actualWeakDualGap (compactPhysicalDualCurrent (actual_compact_dipole_dual_current_data β)) x := by
  obtain ⟨R,A⟩:=actual_compact_physical_dual_current_reps (actual_compact_dipole_dual_current_data β)
  filter_upwards [R,A,ae_actual_depth] with x U V X
  unfold actualWeakDualGap
  rw [U,V,div_pow,div_pow,sq_sqrt (show 0≤radialWeight x.1 from (div_pos (ang_pos X) (sq_pos_of_pos X.1)).le),
    sq_sqrt (show 0≤angularWeight x.1 from (one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))).le)]
  exact sub_le_sub_left (actual_dipole_current_quantitative_saturation x.1 X x.2) _

theorem actual_prescribed_small_dipole_optimal_positive_gap {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) {eps α : ℝ} (E : 0<eps)
    (B : (eps*α)^2<27/4):
    let F:=diskPhysicalHeightL2 (compactDipolePhysicalGraph α)
    ∃!j:DiskEnergyHilbert,PhysicalAffineQESDualCertificate H P F eps j ∧
      (∀k,PhysicalAffineQESDualCertificate H P F eps k→actualWeakAreaDualCost j≤actualWeakAreaDualCost k) ∧
      (∀ᵐx ∂diskMeasure,0<actualWeakDualGap j x) := by
  dsimp only
  let F:=diskPhysicalHeightL2 (compactDipolePhysicalGraph α)
  let k:=compactPhysicalDualCurrent (actual_compact_dipole_dual_current_data (eps*α))
  have K:PhysicalAffineQESDualCertificate H P F eps k:=actual_prescribed_dipole_affine_dual_certificate H P E B.le
  obtain ⟨j,⟨J,M⟩,U⟩:=actual_physical_affine_dual_minimum_exists_unique H P F eps ⟨k,K⟩
  have D:0<1-(4/27)*(eps*α)^2:=by nlinarith only [B]
  have G:=actual_optimal_dual_positive_gap_of_strict_feasible H P F eps j k J K M D
    (actual_dipole_dual_comparison_gap (eps*α))
  refine ⟨j,⟨J,M,G⟩,?_⟩
  intro w W
  exact U w ⟨W.1,W.2.1⟩

#print axioms actual_prescribed_small_dipole_optimal_positive_gap
end AdS4CFT3.DiskQES.Angular
