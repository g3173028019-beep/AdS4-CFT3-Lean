import AdS4CFT3.DiskQESAngularWeightedMeasuredEnergy

/-!
# Finite bilinear weak pairings for actual generated weighted sources

The leading compact-interior solution pairs against each noncompact
correction. Pointwise bilinear energy is dominated by the sum of
their two positive finite energies; the source term pairs against
the correction's continuous globally measurable physical height.
This is sufficient for the leading response weak equation and
the absence of spurious boundary work in cubic optimized entropy.
-/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk Harmonic

local instance weightedCorrectionSourceMeasureFinite : IsFiniteMeasure diskMeasure := by unfold diskMeasure;infer_instance

theorem weighted_radial_response_pair_bound {n : ℝ} {j k : ℝ→ℝ} (J : InteriorSource j) (K : EndpointWeightedSource n k)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    ‖responsePair n j (response n k) t‖≤
      (responseEnergy n j t+responseEnergy n k t)/2 := by
  have P:0≤p t:=div_nonneg (gap T.1.le T.2).le (sq_nonneg _)
  have W:0≤n^2*w t:=mul_nonneg (sq_nonneg _) (one_div_nonneg.mpr (mul_nonneg (sq_nonneg _) (gap T.1.le T.2).le))
  have A:=mul_nonneg P (sq_nonneg (responseSlope n j t+responseSlope n k t))
  have B:=mul_nonneg W (sq_nonneg (response n j t+response n k t))
  have C:=mul_nonneg P (sq_nonneg (responseSlope n j t-responseSlope n k t))
  have D:=mul_nonneg W (sq_nonneg (response n j t-response n k t))
  rw [Real.norm_eq_abs,abs_le]
  unfold responsePair responseEnergy
  rw [(response_deriv n J T).deriv,(weighted_response_deriv (endpoint_source_is_split K) T).deriv]
  constructor <;> nlinarith only [A,B,C,D]

theorem weighted_radial_response_pair_integrable {n : ℝ} (N : 1<n) {j k : ℝ→ℝ}
    (J : InteriorSource j) (K : EndpointWeightedSource n k) (MK : Measurable k):
    IntervalIntegrable (responsePair n j (response n k)) volume 0 1 := by
  let μ:=volume.restrict (Ioo (0:ℝ) 1)
  have P: Measurable p:=by unfold p;fun_prop
  have W: Measurable w:=by unfold w;fun_prop
  have A:=response_slope_measurable n J
  have B:=measurable_weighted_slope n MK
  have C:=response_measurable n J
  have D:=measurable_weighted_response n MK
  have E : Measurable (fun t=>p t*responseSlope n j t*responseSlope n k t+
      n^2*w t*response n j t*response n k t):=by fun_prop
  have H : AEMeasurable (responsePair n j (response n k)) μ := by
    apply E.aemeasurable.congr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
    unfold responsePair;rw [(response_deriv n J T).deriv,(weighted_response_deriv (endpoint_source_is_split K) T).deriv]
  have V: IntervalIntegrable (fun t=>(responseEnergy n j t+responseEnergy n k t)/2) volume 0 1 :=
    ((actual_response_energy_integrable N J).add (actual_weighted_energy_integrable N K)).div_const 2
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at V ⊢
  apply V.mono' H.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
  exact weighted_radial_response_pair_bound J K T

theorem weighted_source_response_integrable {n : ℝ} (N : 1<n) {j k : ℝ→ℝ}
    (J : InteriorSource j) (K : EndpointWeightedSource n k):
    IntervalIntegrable (fun t=>j t*response n k t) volume 0 1 :=
  (J.continuous.continuousOn.mul (weighted_response_closed_cont N K)).intervalIntegrable_of_Icc zero_le_one

theorem weighted_neg_response_pair_integrable {n : ℝ} (N : 1<n) {j k : ℝ→ℝ}
    (J : InteriorSource j) (K : EndpointWeightedSource n k) (MK : Measurable k):
    IntervalIntegrable (responsePair n j (fun t=> -response n k t)) volume 0 1 := by
  have E:responsePair n j (fun t=> -response n k t)=fun t=> -responsePair n j (response n k) t:=by
    funext t;unfold responsePair
    rw [show deriv (fun t=> -response n k t) t= -deriv (response n k) t from deriv.neg]
    ring
  rw [E];exact (weighted_radial_response_pair_integrable N J K MK).neg

theorem weighted_neg_source_response_integrable {n : ℝ} (N : 1<n) {j k : ℝ→ℝ}
    (J : InteriorSource j) (K : EndpointWeightedSource n k):
    IntervalIntegrable (fun t=>j t*(-response n k t)) volume 0 1 := by
  simpa only [mul_neg,Pi.neg_def] using (weighted_source_response_integrable N J K).neg

theorem weighted_projected_source_cross_measured_integrable {n : ℝ} (N : 1<n) {j k l : ℝ→ℝ}
    (J : InteriorSource j) (K : EndpointWeightedSource n k) (L : EndpointWeightedSource (3*n) l)
    (MK : Measurable k) (ML : Measurable l) :
    Integrable (projectedSourceCross n j (fun t=> -response n k t) (fun t=> -response (3*n) l t)) diskMeasure := by
  have N3:1<3*n:=by linarith
  obtain ⟨A,HA⟩:=isCompact_Icc.exists_bound_of_continuousOn (J.continuous.continuousOn (s:=Icc (0:ℝ) 1))
  obtain ⟨B,HB⟩:=isCompact_Icc.exists_bound_of_continuousOn (weighted_response_closed_cont N K)
  obtain ⟨C,HC⟩:=isCompact_Icc.exists_bound_of_continuousOn (weighted_response_closed_cont N3 L)
  have BU:=measurable_weighted_response n MK
  have CU:=measurable_weighted_response (3*n) ML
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

#print axioms weighted_neg_response_pair_integrable
#print axioms weighted_projected_source_cross_measured_integrable
end AdS4CFT3.DiskQES.Angular
