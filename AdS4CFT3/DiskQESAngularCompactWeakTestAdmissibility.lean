import AdS4CFT3.DiskQESAngularWeakHeightAngularDerivative

/-!
# Standard compact C¹ tests satisfy the physical L² test contracts

The two local weak derivative interfaces require that the
ordinary test derivative and the test divided by the square
root of its physical Jacobi weight lie in L². These are
proved for globally continuous compact-chart tests and
continuous partial derivatives. The bounds use the compact
physical disk chart, a strict radial rim/axis gap, and the
exact angular weight lower bound w≥4. Thus the weak height
identities apply to ordinary smooth compact test functions,
not to a specially assumed variational test class.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT
local instance compactWeakTestFinite : IsFiniteMeasure diskMeasure := by unfold diskMeasure;infer_instance

theorem ae_actual_angular_chart : ∀ᵐx ∂diskMeasure,x.2∈Ioc (0:ℝ) (2*π) := by
  unfold diskMeasure
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_snd)).mpr
  exact Eventually.of_forall fun _=>ae_restrict_mem measurableSet_Ioc

theorem continuous_test_chart_bound {ψ : ℝ×ℝ→ℝ} (P : Continuous ψ):
    ∃C≥0,∀x:ℝ×ℝ,x.1∈Icc (0:ℝ) 1→x.2∈Icc (0:ℝ) (2*π)→‖ψ x‖≤C := by
  obtain ⟨C,W⟩:=(isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (P.continuousOn (s:=Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) (2*π)))
  exact ⟨|C|,abs_nonneg _,fun x X Y=>(W x ⟨X,Y⟩).trans (le_abs_self _)⟩

theorem radial_compact_test_measurable {ψ : ℝ×ℝ→ℝ} (P : Measurable ψ) (a b : ℝ):
    Measurable (radialCompactTest a b ψ) := by
  have E:radialCompactTest a b ψ=(Prod.fst ⁻¹' Ioo a b).indicator ψ:=by
    funext x;unfold radialCompactTest;by_cases X:x.1∈Ioo a b <;>simp [Set.indicator,X]
  rw [E];exact P.indicator (measurableSet_Ioo.preimage measurable_fst)

theorem angular_compact_test_measurable {ψ : ℝ×ℝ→ℝ} (P : Measurable ψ) (a b : ℝ):
    Measurable (angularCompactTest a b ψ) := by
  have E:angularCompactTest a b ψ=(Prod.snd ⁻¹' Ioo a b).indicator ψ:=by
    funext x;unfold angularCompactTest;by_cases X:x.2∈Ioo a b <;>simp [Set.indicator,X]
  rw [E];exact P.indicator (measurableSet_Ioo.preimage measurable_snd)

theorem radial_compact_test_memLp {ψ : ℝ×ℝ→ℝ} (P : Continuous ψ) (a b : ℝ):MemLp (radialCompactTest a b ψ) 2 diskMeasure := by
  obtain ⟨C,C0,W⟩:=continuous_test_chart_bound P
  have M:=radial_compact_test_measurable P.measurable a b
  rw [memLp_two_iff_integrable_sq M.aestronglyMeasurable]
  apply (integrable_const (C^2)).mono' ((M.pow_const (2:ℕ)).aestronglyMeasurable)
  filter_upwards [ae_actual_depth,ae_actual_angular_chart] with x X Y
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
  apply (sq_le_sq₀ (abs_nonneg _) C0).mpr
  unfold radialCompactTest;by_cases E:x.1∈Ioo a b
  · rw [Set.indicator_of_mem E];exact (Real.norm_eq_abs _ ▸ W x (Ioo_subset_Icc_self X) (Ioc_subset_Icc_self Y))
  · simp [Set.indicator_of_notMem E,C0]

theorem angular_compact_test_memLp {ψ : ℝ×ℝ→ℝ} (P : Continuous ψ) (a b : ℝ):MemLp (angularCompactTest a b ψ) 2 diskMeasure := by
  obtain ⟨C,C0,W⟩:=continuous_test_chart_bound P
  have M:=angular_compact_test_measurable P.measurable a b
  rw [memLp_two_iff_integrable_sq M.aestronglyMeasurable]
  apply (integrable_const (C^2)).mono' ((M.pow_const (2:ℕ)).aestronglyMeasurable)
  filter_upwards [ae_actual_depth,ae_actual_angular_chart] with x X Y
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
  apply (sq_le_sq₀ (abs_nonneg _) C0).mpr
  unfold angularCompactTest;by_cases E:x.2∈Ioo a b
  · rw [Set.indicator_of_mem E];exact (Real.norm_eq_abs _ ▸ W x (Ioo_subset_Icc_self X) (Ioc_subset_Icc_self Y))
  · simp [Set.indicator_of_notMem E,C0]

theorem radial_weighted_compact_test_memLp {ψ : ℝ×ℝ→ℝ} (P : Continuous ψ) {a b : ℝ} (A : 0<a) (B : b<1):
    MemLp (radialWeightedCompactTest a b ψ) 2 diskMeasure := by
  obtain ⟨C,C0,W⟩:=continuous_test_chart_bound P
  have F:Measurable (fun x:ℝ×ℝ=>radialWeight x.1):=by unfold radialWeight ang;fun_prop
  have M:=radial_compact_test_measurable (P.measurable.div (continuous_sqrt.measurable.comp F)) a b
  change Measurable (radialWeightedCompactTest a b ψ) at M
  let D:=if b≤0 then 1 else sqrt (1-b^2)
  have D0:0<D:=by
    by_cases E:b≤0
    · simp [D,E]
    · simp [D,E,sqrt_pos.mpr (Renyi.Disk.gap (lt_of_not_ge E).le B)]
  rw [memLp_two_iff_integrable_sq M.aestronglyMeasurable]
  apply (integrable_const ((C/D)^2)).mono' ((M.pow_const (2:ℕ)).aestronglyMeasurable)
  filter_upwards [ae_actual_depth,ae_actual_angular_chart] with x X Y
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
  apply (sq_le_sq₀ (abs_nonneg _) (div_nonneg C0 D0.le)).mpr
  unfold radialWeightedCompactTest radialCompactTest
  by_cases E:x.1∈Ioo a b
  · have Pb:0<b:=X.1.trans E.2
    have Q:1-b^2≤radialWeight x.1:=by
      have T:x.1^2≤b^2:=(sq_le_sq₀ X.1.le Pb.le).mpr E.2.le
      have H:(1-b^2)*x.1^2≤1-x.1^2:=by
        have V:=pow_le_one₀ X.1.le X.2.le (n:=2)
        nlinarith only [T,mul_le_mul_of_nonneg_left V (Renyi.Disk.gap Pb.le B).le]
      unfold radialWeight ang;exact (le_div_iff₀ (sq_pos_of_pos X.1)).mpr H
    have R:D≤sqrt (radialWeight x.1):=by unfold D;rw [if_neg (not_le.mpr Pb)];exact sqrt_le_sqrt Q
    rw [Set.indicator_of_mem E,abs_div,abs_of_nonneg (sqrt_nonneg _)]
    exact (div_le_div_of_nonneg_right (by simpa only [Real.norm_eq_abs] using W x (Ioo_subset_Icc_self X) (Ioc_subset_Icc_self Y)) (sqrt_nonneg _)).trans
      (div_le_div_of_nonneg_left C0 D0 R)
  · rw [Set.indicator_of_notMem E,abs_zero];exact div_nonneg C0 D0.le

theorem angular_weighted_compact_test_memLp {ψ : ℝ×ℝ→ℝ} (P : Continuous ψ) (a b : ℝ):
    MemLp (angularWeightedCompactTest a b ψ) 2 diskMeasure := by
  obtain ⟨C,C0,W⟩:=continuous_test_chart_bound P
  have F:Measurable (fun x:ℝ×ℝ=>angularWeight x.1):=by unfold angularWeight ang;fun_prop
  have M:=angular_compact_test_measurable (P.measurable.div (continuous_sqrt.measurable.comp F)) a b
  change Measurable (angularWeightedCompactTest a b ψ) at M
  rw [memLp_two_iff_integrable_sq M.aestronglyMeasurable]
  apply (integrable_const ((C/2)^2)).mono' ((M.pow_const (2:ℕ)).aestronglyMeasurable)
  filter_upwards [ae_actual_depth,ae_actual_angular_chart] with x X Y
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr
  unfold angularWeightedCompactTest angularCompactTest
  by_cases E:x.2∈Ioo a b
  · have R:2≤sqrt (angularWeight x.1):=by
      have Q:=sqrt_le_sqrt (disk_angular_weight_four X)
      norm_num at Q;exact Q
    rw [Set.indicator_of_mem E,abs_div,abs_of_nonneg (sqrt_nonneg _)]
    exact (div_le_div_of_nonneg_right (by simpa only [Real.norm_eq_abs] using W x (Ioo_subset_Icc_self X) (Ioc_subset_Icc_self Y)) (sqrt_nonneg _)).trans
      (div_le_div_of_nonneg_left C0 (by norm_num) R)
  · rw [Set.indicator_of_notMem E,abs_zero];positivity

theorem standard_radial_weak_test {a b : ℝ} {ψ v : ℝ×ℝ→ℝ} (A : 0<a) (AB : a<b) (B : b<1)
    (P : Continuous ψ) (V : Continuous v) (L : ∀φ,ψ (a,φ)=0) (R : ∀φ,ψ (b,φ)=0)
    (D : ∀φ,∀t∈Icc a b,HasDerivAt (fun t=>ψ (t,φ)) (v (t,φ)) t):PhysicalRadialWeakTest a b ψ v :=
  ⟨A,AB,B,L,R,D,fun φ=>(V.comp (by fun_prop)).continuousOn,radial_compact_test_memLp V a b,radial_weighted_compact_test_memLp P A B⟩

theorem standard_angular_weak_test {a b : ℝ} {ψ v : ℝ×ℝ→ℝ} (A : 0<a) (AB : a<b) (B : b<2*π)
    (P : Continuous ψ) (V : Continuous v) (L : ∀t,ψ (t,a)=0) (R : ∀t,ψ (t,b)=0)
    (D : ∀t,∀φ∈Icc a b,HasDerivAt (fun φ=>ψ (t,φ)) (v (t,φ)) φ):PhysicalAngularWeakTest a b ψ v :=
  ⟨A,AB,B,L,R,D,fun t=>(V.comp (by fun_prop)).continuousOn,angular_compact_test_memLp V a b,angular_weighted_compact_test_memLp P a b⟩

#print axioms radial_weighted_compact_test_memLp
#print axioms angular_weighted_compact_test_memLp
end AdS4CFT3.DiskQES.Angular
