import AdS4CFT3.DiskQESAngularWeightedPrimitiveLimits

/-!
# Positive Green branch comparison controls the noncompact axial tail

The anchored/regular branch ratio is increasing by the exact
unit Wronskian. For t≤s this gives anchor(t)U(s)≤U(t)anchor(s).
Hence the singular anchor factor multiplying the actual tail
integral is bounded after division by the regular U(t) by the
vanishing tail of the integrable anchor-weighted source.
This proves regular axial scaling without treating the
singular companion as a globally bounded function.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk

theorem quotient_mode_strict_mono {n : ℝ} (N : 1<n):
    StrictMonoOn (quotientMode n) (Ioo 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
  · intro x T;exact (quotient_derivative N T).continuousAt.continuousWithinAt
  · intro x T
    rw [interior_Ioo] at T
    rw [(quotient_derivative N T).deriv]
    exact div_pos zero_lt_one (mul_pos (div_pos (gap T.1.le T.2) (sq_pos_of_pos T.1))
      (sq_pos_of_pos (axis_mode_positive N ⟨T.1.le,T.2⟩)))

theorem anchor_regular_order {n t s : ℝ} (N : 1<n)
    (T : t∈Ioo (0:ℝ) 1) (S : s∈Ioo (0:ℝ) 1) (L : t≤s):
    anchorMode n t*U n s≤U n t*anchorMode n s := by
  have E:quotientMode n t≤quotientMode n s:=(quotient_mode_strict_mono N).monotoneOn T S L
  unfold quotientMode at E
  exact (div_le_div_iff₀ (axis_mode_positive N ⟨T.1.le,T.2⟩) (axis_mode_positive N ⟨S.1.le,S.2⟩)).mp E |>.trans_eq (mul_comm _ _)

theorem weighted_axis_tail_bound {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : EndpointWeightedSource n j)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    ‖anchorMode n t*toAxis n j t/U n t‖≤∫x in t..1,‖anchorMode n x*j x‖ := by
  have A:0<anchorMode n t:=anchored_positive N T
  have Upos:0<U n t:=axis_mode_positive N ⟨T.1.le,T.2⟩
  have I:IntervalIntegrable (fun x=>‖U n x*j x‖) volume t 1:=
    ((endpoint_source_is_split S).axisIntegral t T).norm
  have J:(IntervalIntegrable (fun x=>‖anchorMode n x*j x‖) volume t 1) := by
    apply (endpoint_anchor_integrable S).norm.mono_set
    rw [uIcc_of_le T.2.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc T.1.le le_rfl
  have K:=intervalIntegral.integral_mono_on_of_le_Ioo T.2.le
    (I.const_mul (anchorMode n t)) (J.const_mul (U n t))
    (fun s X=>by
      have V:s∈Ioo (0:ℝ) 1:=⟨T.1.trans X.1,X.2⟩
      rw [norm_mul,norm_mul,Real.norm_of_nonneg (axis_mode_positive N ⟨V.1.le,V.2⟩).le,
        Real.norm_of_nonneg (anchored_positive N V).le]
      have W:=mul_le_mul_of_nonneg_right (anchor_regular_order N T V X.1.le) (norm_nonneg (j s))
      nlinarith only [W])
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at K
  rw [norm_div, norm_mul,Real.norm_of_nonneg A.le,Real.norm_of_nonneg Upos.le]
  apply (div_le_iff₀ Upos).mpr
  calc
    anchorMode n t*‖toAxis n j t‖≤anchorMode n t*(∫x in t..1,‖U n x*j x‖):=
      mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm T.2.le) A.le
    _≤U n t*(∫x in t..1,‖anchorMode n x*j x‖):=K
    _=_:=mul_comm _ _

theorem weighted_axis_tail_scaled_zero {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : EndpointWeightedSource n j):
    Tendsto (fun t=>anchorMode n t*toAxis n j t/U n t) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ (weighted_tail_norm_vanishes S)
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t T
  exact weighted_axis_tail_bound N S T

theorem weighted_axis_response_scaled {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : EndpointWeightedSource n j):
    Tendsto (fun t=>response n j t/U n t) (𝓝[<] (1:ℝ)) (𝓝 (-fromRim n j 1)) := by
  have H:=((endpoint_closed_axis_limit (weighted_coeff_closed_cont S).1).neg.sub (weighted_axis_tail_scaled_zero N S))
  rw [sub_zero] at H
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t T
  unfold response
  field_simp [(axis_mode_positive N ⟨T.1.le,T.2⟩).ne'] <;>ring

#print axioms weighted_axis_response_scaled
end AdS4CFT3.DiskQES.Angular
