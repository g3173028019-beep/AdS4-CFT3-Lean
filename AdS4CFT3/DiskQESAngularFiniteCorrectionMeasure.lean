import AdS4CFT3.DiskQESAngularFiniteCorrectionCore

/-! Measurable, finite source products of the actual Green responses. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
local instance correctionSourceMeasureFinite : IsFiniteMeasure diskMeasure := by unfold diskMeasure;infer_instance

theorem projected_source_cross_measured_integrable {n : ℝ} (N : 1<n) {j k l : ℝ→ℝ}
    (J : InteriorSource j) (K : InteriorSource k) (L : InteriorSource l) :
    Integrable (projectedSourceCross n j (fun t=> -response n k t) (fun t=> -response (3*n) l t)) diskMeasure := by
  have N3:1<3*n:=by linarith
  obtain ⟨A,HA⟩:=isCompact_Icc.exists_bound_of_continuousOn (J.continuous.continuousOn (s:=Icc (0:ℝ) 1))
  obtain ⟨B,HB⟩:=isCompact_Icc.exists_bound_of_continuousOn (response_continuous_closed N K)
  obtain ⟨C,HC⟩:=isCompact_Icc.exists_bound_of_continuousOn (response_continuous_closed N3 L)
  have BU:=response_measurable n K
  have CU:=response_measurable (3*n) L
  have JU:=J.continuous.measurable
  have E:Measurable (projectedSourceCross n j (fun t=> -response n k t) (fun t=> -response (3*n) l t)):=by
    unfold projectedSourceCross crossModeR
    exact ((JU.comp measurable_fst).mul (measurable_cos.comp (measurable_const.mul measurable_snd))).mul
      (((BU.comp measurable_fst).neg.mul (measurable_cos.comp (measurable_const.mul measurable_snd))).add
        ((CU.comp measurable_fst).neg.mul (measurable_cos.comp (measurable_const.mul measurable_snd))))
  apply (integrable_const (|A| *(|B|+|C|))).mono' E.aestronglyMeasurable
  filter_upwards [ae_actual_depth] with x X
  have T:=Ioo_subset_Icc_self X
  have D1:‖j x.1‖≤|A|:=(HA _ T).trans (le_abs_self _)
  have D2:‖response n k x.1‖≤|B|:=(HB _ T).trans (le_abs_self _)
  have D3:‖response (3*n) l x.1‖≤|C|:=(HC _ T).trans (le_abs_self _)
  have X0:‖cos (n*x.2)‖ ≤1:=by rw [Real.norm_eq_abs];exact abs_cos_le_one _
  have X3:‖cos (3*n*x.2)‖≤1:=by rw [Real.norm_eq_abs];exact abs_cos_le_one _
  unfold projectedSourceCross crossModeR
  rw [norm_mul,norm_mul]
  have E1:‖j x.1‖ *‖cos (n*x.2)‖ ≤|A|:=by
    exact (mul_le_mul D1 X0 (norm_nonneg _) (abs_nonneg _)).trans_eq (mul_one _)
  apply mul_le_mul E1 _ (norm_nonneg _) (abs_nonneg _)
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_neg,norm_neg]
  exact add_le_add ((mul_le_mul D2 X0 (norm_nonneg _) (abs_nonneg _)).trans_eq (mul_one _))
    ((mul_le_mul D3 X3 (norm_nonneg _) (abs_nonneg _)).trans_eq (mul_one _))

#print axioms correction_quad_integrable
end AdS4CFT3.DiskQES.Angular
