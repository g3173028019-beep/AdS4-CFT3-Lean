import AdS4CFT3.DiskQESAngularWeightedPrimitiveLimits

/-!
# True UV anchor and cubic height of the weighted correction

The singular J_n(t) has t J_n(t)→−n². The weighted primitive
fromRim(t)=o(t) therefore removes its contribution to the
actual rim flux. The other term has the normalized anchor flux
and the finite full regular weighted integral. This supplies
the true O(t³) height and O(t²) slope, including noncompact
generated source profiles.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk

theorem weighted_rim_height_zero {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : EndpointWeightedSource n j):
    Tendsto (response n j) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨A,_,C,_⟩:=regulated_anchors N
  have H:=(UD n (x:=0) le_rfl zero_lt_one).continuousAt.continuousWithinAt.tendsto (s:=Ioi (0:ℝ))
  rw [U_zero] at H
  have F:=endpoint_closed_rim_limit (weighted_coeff_closed_cont S).1
  have Z:fromRim n j 0=0:=by simp [fromRim]
  rw [Z] at F
  have G:=C.continuousWithinAt.tendsto (s:=Ioi (0:ℝ));rw [A] at G
  have K:=(H.neg.mul F).sub (G.mul (endpoint_closed_rim_limit (weighted_coeff_closed_cont S).2))
  simp only [mul_zero,zero_mul,sub_zero] at K
  exact K

theorem scaled_J_rim (n : ℝ):
    Tendsto (fun t=>t*J n t) (𝓝[>] (0:ℝ)) (𝓝 (-n^2)) := by
  have A:ContinuousAt (B n) 0:=(BD n (x:=0) le_rfl zero_lt_one).continuousAt
  have C:ContinuousAt (scaledJ n) 0:=by unfold scaledJ;fun_prop
  have H:=C.continuousWithinAt.tendsto (s:=Ioi (0:ℝ))
  have E:scaledJ n 0=-n^2:=by simp [scaledJ,B,ratio];ring
  rw [E] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with t (T:0<t)
  exact scaled_current n T.ne'

theorem weighted_rim_flux {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : EndpointWeightedSource n j):
    Tendsto (responseFlux n j) (𝓝[>] (0:ℝ)) (𝓝 (-toAxis n j 0)) := by
  have A:=((scaled_J_rim n).mul (weighted_rim_primitive_small S)).neg
  rw [mul_zero,neg_zero] at A
  have B:=(anchor_flux_limit N).mul (endpoint_closed_rim_limit (weighted_coeff_closed_cont S).2)
  rw [one_mul] at B
  have H:=A.sub B;rw [zero_sub] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with t (T:0<t)
  unfold responseFlux
  field_simp [T.ne'] <;>ring

theorem weighted_rim_slope_coefficient {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : EndpointWeightedSource n j):
    Tendsto (fun t=>responseSlope n j t/t^2) (𝓝[>] (0:ℝ)) (𝓝 (-toAxis n j 0)) := by
  have C:Continuous (fun t:ℝ=>1-t^2):=by fun_prop
  have D:=C.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ))
  norm_num at D
  have L:=(weighted_rim_flux N S).div D one_ne_zero;rw [div_one] at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
  have E:=weighted_response_current (endpoint_source_is_split S) T
  rw [(weighted_response_deriv (endpoint_source_is_split S) T).deriv] at E
  change responseFlux n j t/(1-t^2)=responseSlope n j t/t^2
  rw [←E];unfold p
  field_simp [T.1.ne',(gap T.1.le T.2).ne'] <;>ring

theorem weighted_rim_cubic_height {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : EndpointWeightedSource n j):
    Tendsto (fun t=>response n j t/t^3) (𝓝[>] (0:ℝ)) (𝓝 (-toAxis n j 0/3)) := by
  have H:=(weighted_rim_slope_coefficient N S).div_const 3
  have V:Tendsto (fun t:ℝ=>responseSlope n j t/(3*t^2)) (𝓝[>] (0:ℝ)) (𝓝 (-toAxis n j 0/3)):=by
    apply H.congr;intro t;ring
  have G:Continuous (fun t:ℝ=>t^3):=by fun_prop
  have G0:=G.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ))
  norm_num at G0
  apply HasDerivAt.lhopital_zero_right_on_Ioo (b:=1) (by norm_num)
    (fun t T=>weighted_response_deriv (endpoint_source_is_split S) T) _ _
    (weighted_rim_height_zero N S) G0 V
  · intro t T
    convert (hasDerivAt_id' t).fun_pow 3 using 1 <;>norm_num
  · intro t T;exact mul_ne_zero (by norm_num) (pow_ne_zero _ T.1.ne')

#print axioms weighted_rim_flux
#print axioms weighted_rim_cubic_height
end AdS4CFT3.DiskQES.Angular
