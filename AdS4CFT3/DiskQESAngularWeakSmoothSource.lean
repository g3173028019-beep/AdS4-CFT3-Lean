import AdS4CFT3.DiskQESAngularSources
import AdS4CFT3.DiskQESAngularEndpointCurrent

/-!
# Physical weak Jacobi pairing for smooth interior bulk-entropy sources

Extending the earlier ring identity, the actual normalized hemisphere
Green convolution for continuous compact-interior j has limiting
radial flux finite at the UV rim and zero at the regular axis.
For an anchored regular comparison function η with finite paired
Jacobi integral, integrating the true radial current equation yields
∫[p u' η'+n² w u η]+∫jη=0. This handles the actual n/3n correction
rather than relying on a formal stationarity premise.
-/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk

theorem from_rim_zero_eventually (n : ℝ) {j : ℝ→ℝ} (S : InteriorSource j):
    ∀ᶠ t in 𝓝 (0:ℝ),fromRim n j t=0 := by
  have H:=tail_integral_zero (a:=0) (fun h=>(lt_irrefl (0:ℝ)) (S.support h).1) (anchorMode n)
  filter_upwards [H] with t T
  unfold fromRim;rw [intervalIntegral.integral_symm,T,neg_zero]

theorem to_axis_zero_eventually (n : ℝ) {j : ℝ→ℝ} (S : InteriorSource j):
    ∀ᶠ t in 𝓝 (1:ℝ),toAxis n j t=0 :=
  tail_integral_zero (fun h=>(lt_irrefl (1:ℝ)) (S.support h).2) (U n)

theorem response_flux_rim {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : InteriorSource j):
    Tendsto (responseFlux n j) (𝓝[>] (0:ℝ)) (𝓝 (-toAxis n j 0)) := by
  have C:=(coef_deriv n S 0).2.continuousAt.continuousWithinAt.tendsto (s:=Ioi (0:ℝ))
  have L:=(anchor_flux_limit N).neg.mul C
  rw [neg_one_mul] at L
  apply L.congr'
  filter_upwards [(from_rim_zero_eventually n S).filter_mono nhdsWithin_le_nhds] with t T
  unfold responseFlux;rw [T,mul_zero,zero_sub];ring

theorem response_flux_axis {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : InteriorSource j):
    Tendsto (responseFlux n j) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have C:=(coef_deriv n S 1).1.continuousAt.continuousWithinAt.tendsto (s:=Iio (1:ℝ))
  have L:=(axis_current_zero N).neg.mul C
  rw [neg_zero,zero_mul] at L
  apply L.congr'
  filter_upwards [(to_axis_zero_eventually n S).filter_mono nhdsWithin_le_nhds] with t T
  unfold responseFlux;rw [T,mul_zero,sub_zero]

theorem response_flux_actual_d {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : InteriorSource j)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt (responseFlux n j) (n^2*w t*response n j t+j t) t := by
  apply (response_equation N S T).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with x X using (response_current n S X).symm

def responsePair (n : ℝ) (j η : ℝ→ℝ) (t : ℝ) :=
  p t*deriv (response n j) t*deriv η t+n^2*w t*response n j t*η t

theorem weak_response_source {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : InteriorSource j)
    {η : ℝ→ℝ} (H : ∀t∈Ioo (0:ℝ) 1,DifferentiableAt ℝ η t)
    (UV : Tendsto η (𝓝[>] (0:ℝ)) (𝓝 0)) {axis : ℝ}
    (IR : Tendsto η (𝓝[<] (1:ℝ)) (𝓝 axis))
    (I : IntervalIntegrable (responsePair n j η) volume 0 1)
    (J0 : IntervalIntegrable (fun t=>j t*η t) volume 0 1):
    (∫t in (0:ℝ)..1,responsePair n j η t)+(∫t in (0:ℝ)..1,j t*η t)=0 := by
  have A:=(response_flux_rim N S).mul UV;rw [mul_zero] at A
  have B:=(response_flux_axis N S).mul IR;rw [zero_mul] at B
  have D (t:ℝ) (T:t∈Ioo (0:ℝ) 1):HasDerivAt (fun x=>responseFlux n j x*η x)
      (responsePair n j η t+j t*η t) t:=by
    apply ((response_flux_actual_d N S T).fun_mul (H t T).hasDerivAt).congr_deriv
    unfold responsePair;rw [response_current n S T];ring
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by norm_num : (0:ℝ)<1) D (I.add J0) A B
  rwa [intervalIntegral.integral_add I J0,sub_zero] at E

theorem weak_response_against_response {n : ℝ} (N : 1<n) {j k : ℝ→ℝ}
    (S : InteriorSource j) (K : InteriorSource k)
    (I : IntervalIntegrable (responsePair n j (response n k)) volume 0 1)
    (J0 : IntervalIntegrable (fun t=>j t*response n k t) volume 0 1):
    (∫t in (0:ℝ)..1,responsePair n j (response n k) t)+(∫t in (0:ℝ)..1,j t*response n k t)=0 :=
  weak_response_source N S (fun t T=>(response_deriv n K T).differentiableAt)
    (physical_anchors N K).1 (physical_anchors N K).2 I J0

#print axioms weak_response_source
end AdS4CFT3.DiskQES.Angular
