import AdS4CFT3.DiskQESAngularSmoothCompactLinearFields
import AdS4CFT3.DiskQESAngularExactWeakAreaLocalEllipticity

/-!
# Actual solution-specific scaled-slope bound and uniform local Hessian
For a fixed true smooth compact chart shape ψ, the actual
Gram excess is bounded on the measured physical disk.
The exact amplitude εψ multiplies this Gram excess by ε².
Therefore for sufficiently small ε depending on the
given shape, the true nonlinear area Hessian has a
uniform lower quadratic bound in the complete weak
energy space. This is not a global bound on arbitrary
finite-energy competitors, which fails at the axis.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem actual_compact_gram_ae_bounded {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    {a b : ℝ} (A : 0<a) (B : b<1) (S : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0):
    ∃M≥0,∀ᵐx ∂diskMeasure,graphNorm (compactChartGraph ψ) x.1 x.2≤M := by
  have F:Continuous (smoothCompactGramField ψ):=(smooth_compact_linear_fields_contDiff C A B S).2.2.continuous
  obtain ⟨M,L⟩:=(isCompact_Icc.prod (isCompact_Icc (a:=(0:ℝ)) (b:=2*π))).exists_bound_of_continuousOn F.continuousOn
  refine ⟨max 0 M,le_max_left _ _,?_⟩
  filter_upwards [ae_actual_angular_chart,ae_actual_depth] with x X T
  have E:smoothCompactGramField ψ x=graphNorm (compactChartGraph ψ) x.1 x.2:=by
    unfold smoothCompactGramField compactPhysicalInteriorExtension graphNorm
    simp only [if_pos T,←compact_chart_radial_eq C,←compact_chart_angular_eq C]
  rw [←E]
  by_cases U:x.1∈Icc a b
  · exact (le_abs_self _).trans ((by simpa only [Real.norm_eq_abs] using L x ⟨U,Ioc_subset_Icc_self X⟩ :
      |smoothCompactGramField ψ x|≤M).trans (le_max_right _ _))
  · rw [(smooth_compact_linear_fields_support C S U).2.2]
    exact le_max_left _ _

theorem smooth_scaled_compact_chart_periodic {ψ : ℝ×ℝ→ℝ}
    (P : CirclePeriodicGraph (compactChartGraph ψ)) (eps : ℝ):
    CirclePeriodicGraph (compactChartGraph (smoothScaledCompactChart ψ eps)) := by
  intro t φ
  change eps*ψ (t,φ+2*π)=eps*ψ (t,φ)
  exact congrArg (fun z=>eps*z) (P t φ)

theorem smooth_scaled_compact_chart_support {ψ : ℝ×ℝ→ℝ} {a b : ℝ}
    (S : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0) (eps : ℝ):
    ∀x:ℝ×ℝ,x.1∉Icc a b→smoothScaledCompactChart ψ eps x=0 := by
  intro x X
  unfold smoothScaledCompactChart
  rw [S x X,mul_zero]

theorem actual_smooth_scaled_graph_gram {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    (eps : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    graphNorm (compactChartGraph (smoothScaledCompactChart ψ eps)) t φ=
      eps^2*graphNorm (compactChartGraph ψ) t φ := by
  unfold graphNorm
  rw [smooth_scaled_compact_graph_radial C eps T,smooth_scaled_compact_graph_angular C eps T]
  unfold K
  ring

theorem actual_smooth_scaled_physical_gradient_bound {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    (P : CirclePeriodicGraph (compactChartGraph ψ)) {a b : ℝ} (A : 0<a) (B : b<1)
    (S : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0) {M eps : ℝ}
    (N : ∀ᵐx ∂diskMeasure,graphNorm (compactChartGraph ψ) x.1 x.2≤M) (E : eps^2*M≤1):
    let H:=compact_chart_trial_physical (smooth_scaled_compact_chart_contDiff C eps)
      (smooth_scaled_compact_chart_periodic P eps) A B (smooth_scaled_compact_chart_support S eps)
    let u:=diskEnergyVector H
    ∀ᵐx ∂diskMeasure,x.1^2*((u 0 x)^2+(u 1 x)^2)≤1 := by
  dsimp only
  let h:=compactChartGraph (smoothScaledCompactChart ψ eps)
  let H:=compact_chart_trial_physical (smooth_scaled_compact_chart_contDiff C eps)
      (smooth_scaled_compact_chart_periodic P eps) A B (smooth_scaled_compact_chart_support S eps)
  let u:=diskEnergyVector H
  have R:((u 0):ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedR h:=(physical_weighted_R_memLp H).coeFn_toLp
  have T:((u 1):ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedA h:=(physical_weighted_A_memLp H).coeFn_toLp
  filter_upwards [R,T,ae_actual_depth,N] with x R0 T0 X N0
  change x.1^2*((u 0 x)^2+(u 1 x)^2)≤1
  rw [R0,T0]
  unfold physicalWeightedR physicalWeightedA
  rw [mul_pow,mul_pow,sq_sqrt (show 0≤radialWeight x.1 from (div_pos (ang_pos X) (sq_pos_of_pos X.1)).le),
    sq_sqrt (show 0≤angularWeight x.1 from (one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))).le)]
  change x.1^2*(radialWeight x.1*(graphRadial h x.1 x.2)^2+angularWeight x.1*(graphAngular h x.1 x.2)^2)≤1
  have D:x.1^2*(radialWeight x.1*(graphRadial h x.1 x.2)^2+angularWeight x.1*(graphAngular h x.1 x.2)^2)=
      graphNorm h x.1 x.2:=by
    unfold graphNorm K radialWeight angularWeight
    field_simp [X.1.ne',(ang_pos X).ne']
  rw [D]
  change graphNorm (compactChartGraph (smoothScaledCompactChart ψ eps)) x.1 x.2≤1
  rw [actual_smooth_scaled_graph_gram C eps X]
  exact (mul_le_mul_of_nonneg_left N0 (sq_nonneg eps)).trans E

theorem actual_smooth_compact_solution_small_amplitude_hessian {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    (P : CirclePeriodicGraph (compactChartGraph ψ)) {a b : ℝ} (A : 0<a) (B : b<1)
    (S : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0):
    ∃M≥0,∀eps:ℝ,eps^2*M≤1→
      let H:=compact_chart_trial_physical (smooth_scaled_compact_chart_contDiff C eps)
        (smooth_scaled_compact_chart_periodic P eps) A B (smooth_scaled_compact_chart_support S eps)
      ∀v:DiskEnergyHilbert,‖v‖^2/3≤actualWeakAreaSecondVariation (diskEnergyVector H) v := by
  obtain ⟨M,M0,N⟩:=actual_compact_gram_ae_bounded C A B S
  refine ⟨M,M0,?_⟩
  intro eps E H v
  exact actual_weak_area_local_hessian_ellipticity v (actual_smooth_scaled_physical_gradient_bound C P A B S N E)

#print axioms actual_smooth_compact_solution_small_amplitude_hessian
end AdS4CFT3.DiskQES.Angular
