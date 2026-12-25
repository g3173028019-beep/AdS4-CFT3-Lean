import AdS4CFT3.DiskQESAngularFiniteHarmonicMeasure

/-!
# Actual finite smooth-source weak pairings, without extra radial assumptions

Both response energy densities are continuous and finite on the
closed hemisphere. Their cross Jacobi pairing is dominated by one
half of the sum of those positive densities. The source product is
continuous on the closed compact interval. This derives the
integrability hypotheses of the smooth-source weak identity for
arbitrary two actual normalized Green responses of the same mode.
-/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk

theorem radial_response_pair_bound {n : ℝ} {j k : ℝ→ℝ} (J : InteriorSource j) (K : InteriorSource k)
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
  rw [(response_deriv n J T).deriv,(response_deriv n K T).deriv]
  constructor <;> nlinarith only [A,B,C,D]

theorem radial_response_pair_integrable {n : ℝ} (N : 1<n) {j k : ℝ→ℝ}
    (J : InteriorSource j) (K : InteriorSource k):
    IntervalIntegrable (responsePair n j (response n k)) volume 0 1 := by
  let μ:=volume.restrict (Ioo (0:ℝ) 1)
  have P: Measurable p:=by unfold p;fun_prop
  have W: Measurable w:=by unfold w;fun_prop
  have A:=response_slope_measurable n J
  have B:=response_slope_measurable n K
  have C:=response_measurable n J
  have D:=response_measurable n K
  have E : Measurable (fun t=>p t*responseSlope n j t*responseSlope n k t+
      n^2*w t*response n j t*response n k t):=by fun_prop
  have H : AEMeasurable (responsePair n j (response n k)) μ := by
    apply E.aemeasurable.congr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
    unfold responsePair;rw [(response_deriv n J T).deriv,(response_deriv n K T).deriv]
  have V: IntervalIntegrable (fun t=>(responseEnergy n j t+responseEnergy n k t)/2) volume 0 1 :=
    ((actual_response_energy_integrable N J).add (actual_response_energy_integrable N K)).div_const 2
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at V ⊢
  apply V.mono' H.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
  exact radial_response_pair_bound J K T

theorem actual_source_response_integrable {n : ℝ} (N : 1<n) {j k : ℝ→ℝ}
    (J : InteriorSource j) (K : InteriorSource k):
    IntervalIntegrable (fun t=>j t*response n k t) volume 0 1 :=
  (J.continuous.continuousOn.mul (response_continuous_closed N K)).intervalIntegrable_of_Icc zero_le_one

theorem actual_weak_smooth_response {n : ℝ} (N : 1<n) {j k : ℝ→ℝ}
    (J : InteriorSource j) (K : InteriorSource k):
    (∫t in (0:ℝ)..1,responsePair n j (response n k) t)+(∫t in (0:ℝ)..1,j t*response n k t)=0 :=
  weak_response_against_response N J K (radial_response_pair_integrable N J K) (actual_source_response_integrable N J K)

theorem actual_neg_response_pair_integrable {n : ℝ} (N : 1<n) {j k : ℝ→ℝ}
    (J : InteriorSource j) (K : InteriorSource k):
    IntervalIntegrable (responsePair n j (fun t=> -response n k t)) volume 0 1 := by
  have E:responsePair n j (fun t=> -response n k t)=fun t=> -responsePair n j (response n k) t:=by
    funext t;unfold responsePair
    rw [show deriv (fun t=> -response n k t) t= -deriv (response n k) t from deriv.neg]
    ring
  rw [E];exact (radial_response_pair_integrable N J K).neg

theorem actual_neg_source_response_integrable {n : ℝ} (N : 1<n) {j k : ℝ→ℝ}
    (J : InteriorSource j) (K : InteriorSource k):
    IntervalIntegrable (fun t=>j t*(-response n k t)) volume 0 1 := by
  simpa only [mul_neg,Pi.neg_def] using (actual_source_response_integrable N J K).neg

#print axioms actual_weak_smooth_response
end AdS4CFT3.DiskQES.Angular
