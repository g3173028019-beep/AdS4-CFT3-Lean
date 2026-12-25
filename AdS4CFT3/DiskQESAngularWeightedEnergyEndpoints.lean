import AdS4CFT3.DiskQESAngularWeightedAxisFlux
import AdS4CFT3.DiskQESAngularWeightedRimResponse
import AdS4CFT3.DiskQESAngularWeightedSourceConvolution

/-!
# True finite energy and boundary work for the noncompact Green response

Its UV cubic height/slope and regular axial power are derived
from the endpoint-weighted source, not separately postulated.
At the axis the energy factors are B_n²/(1−t²), tending to
zero for n>1; at the rim the actual weighted energies also
vanish. Consequently the radial energy extends continuously
to both physical endpoints.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk

theorem weighted_axis_height_zero {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : EndpointWeightedSource n j):
    Tendsto (response n j) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have H:=(weighted_axis_height_B N S).mul (actual_B_axis_zero (show 0<n by linarith))
  rw [mul_zero] at H
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t T
  have V:B n t≠0:=(rpow_pos_of_pos (pos T.1.le T.2) _).ne'
  exact div_mul_cancel₀ _ V

theorem weighted_axis_flux_zero {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : EndpointWeightedSource n j):
    Tendsto (responseFlux n j) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have H:=(weighted_axis_flux_B N S).mul (actual_B_axis_zero (show 0<n by linarith))
  rw [mul_zero] at H
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t T
  have V:B n t≠0:=(rpow_pos_of_pos (pos T.1.le T.2) _).ne'
  exact div_mul_cancel₀ _ V

theorem weighted_response_closed_cont {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : EndpointWeightedSource n j):
    ContinuousOn (response n j) (Icc 0 1) := by
  obtain ⟨E,F⟩:=response_endpoints N j
  intro t T
  rcases T.1.lt_or_eq with A|rfl
  · rcases T.2.lt_or_eq with B|rfl
    · exact (weighted_response_deriv (endpoint_source_is_split S) ⟨A,B⟩).continuousAt.continuousWithinAt
    · apply ContinuousWithinAt.mono _ (show Icc (0:ℝ) 1⊆Iic 1 from fun _ X=>X.2)
      apply continuousWithinAt_Iio_iff_Iic.mp
      change Tendsto _ _ (𝓝 (response n j 1))
      rw [F];exact weighted_axis_height_zero N S
  · apply ContinuousWithinAt.mono _ (show Icc (0:ℝ) 1⊆Ici 0 from fun _ X=>X.1)
    apply continuousWithinAt_Ioi_iff_Ici.mp
    change Tendsto _ _ (𝓝 (response n j 0))
    rw [E];exact weighted_rim_height_zero N S

theorem weighted_energy_rim_limit {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : EndpointWeightedSource n j):
    Tendsto (responseEnergy n j) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have V:=weighted_rim_slope_coefficient N S
  have H:=weighted_rim_cubic_height N S
  have X:Tendsto (fun t:ℝ=>t) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have C:Continuous (fun t:ℝ=>1-t^2):=by fun_prop
  have G:=C.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ))
  norm_num at G
  have A:=((G.mul (X.pow 2)).mul (V.pow 2));norm_num at A
  have B:=(((X.pow 4).mul (H.pow 2)).div G one_ne_zero).const_mul (n^2);norm_num at B
  have L:=A.add B;rw [zero_add] at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
  change (1-t^2)*t^2*(responseSlope n j t/t^2)^2+
    n^2*(t^4*(response n j t/t^3)^2/(1-t^2))=responseEnergy n j t
  unfold responseEnergy p w
  field_simp [T.1.ne',(gap T.1.le T.2).ne'] <;>ring

theorem weighted_energy_axis_limit {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : EndpointWeightedSource n j):
    Tendsto (responseEnergy n j) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have X:Tendsto (fun t:ℝ=>t) (𝓝[<] (1:ℝ)) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
  have A:=((X.pow 2).mul ((weighted_axis_flux_B N S).pow 2)).mul (axis_factor_vanishes N)
  have L2:=((((weighted_axis_height_B N S).pow 2).const_mul (n^2)).div (X.pow 2) (by norm_num)).mul (axis_factor_vanishes N)
  rw [mul_zero] at A L2
  have H:=A.add L2;rw [zero_add] at H
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t T
  have P:=weighted_response_current (endpoint_source_is_split S) T
  rw [(weighted_response_deriv (endpoint_source_is_split S) T).deriv] at P
  have V:0<B n t:=rpow_pos_of_pos (pos T.1.le T.2) _
  change t^2*(responseFlux n j t/B n t)^2*((B n t)^2/(1-t^2))+
    n^2*(response n j t/B n t)^2/t^2*((B n t)^2/(1-t^2))=responseEnergy n j t
  rw [←P]
  unfold responseEnergy p w
  field_simp [T.1.ne',(gap T.1.le T.2).ne',V.ne'] <;>ring

theorem weighted_slope_continuous {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : EndpointWeightedSource n j)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    ContinuousAt (responseSlope n j) t := by
  apply ((weighted_response_radial_C2 N (endpoint_source_is_split S) t T).2.continuousAt).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with x X using (weighted_response_deriv (endpoint_source_is_split S) X).deriv.symm

theorem weighted_response_energy_closed {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : EndpointWeightedSource n j):
    ContinuousOn (responseEnergy n j) (Icc 0 1) := by
  intro t T
  rcases T.1.lt_or_eq with A|rfl
  · rcases T.2.lt_or_eq with B|rfl
    · have X:t∈Ioo (0:ℝ) 1:=⟨A,B⟩
      have R:=(weighted_response_deriv (endpoint_source_is_split S) X).continuousAt
      have D:=weighted_slope_continuous N S X
      have U:ContinuousAt (fun t:ℝ=>t^2) t:=continuousAt_id.pow 2
      have V:ContinuousAt (fun t:ℝ=>1-t^2) t:=continuousAt_const.sub U
      have Cp:ContinuousAt p t:=V.div U (pow_ne_zero _ A.ne')
      have NZ:t^2*(1-t^2)≠0:=mul_ne_zero (pow_ne_zero 2 A.ne') (gap A.le B).ne'
      have Cw:ContinuousAt w t:=continuousAt_const.div (U.mul V) NZ
      exact ((Cp.mul (D.pow 2)).add ((Cw.const_mul (n^2)).mul (R.pow 2))).continuousWithinAt
    · apply ContinuousWithinAt.mono _ (show Icc (0:ℝ) 1⊆Iic 1 from fun _ X=>X.2)
      apply continuousWithinAt_Iio_iff_Iic.mp
      change Tendsto _ _ (𝓝 (responseEnergy n j 1))
      have E:responseEnergy n j 1=0:=by unfold responseEnergy p w;norm_num
      rw [E];exact weighted_energy_axis_limit N S
  · apply ContinuousWithinAt.mono _ (show Icc (0:ℝ) 1⊆Ici 0 from fun _ X=>X.1)
    apply continuousWithinAt_Ioi_iff_Ici.mp
    change Tendsto _ _ (𝓝 (responseEnergy n j 0))
    have E:responseEnergy n j 0=0:=by unfold responseEnergy p w;norm_num
    rw [E];exact weighted_energy_rim_limit N S

theorem actual_weighted_energy_integrable {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : EndpointWeightedSource n j):
    IntervalIntegrable (responseEnergy n j) volume 0 1 :=
  (weighted_response_energy_closed N S).intervalIntegrable_of_Icc zero_le_one

#print axioms actual_weighted_energy_integrable
end AdS4CFT3.DiskQES.Angular
