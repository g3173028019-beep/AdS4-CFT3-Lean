import AdS4CFT3.DiskQESAngularWeightedAxisComparison

/-!
# True regular-axis height and current scaling for the noncompact response

The ratio of the singular-companion flux to its height tends to n.
Together with the actual branch comparison this controls the
singular tail contribution even after dividing by the vanishing
regular power B_n. The height and flux of the actual weighted
response have the true regular-branch leading coefficients,
without compact support of the correcting source.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk

theorem anchor_flux_ratio_exact {n : ℝ} (N : 1<n) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    anchorFlux n t/anchorMode n t=
      n*((n-t)-(n+t)*(B n t)^2)/(t*((1+n*t)*(B n t)^2+(n*t-1))) := by
  have V:0<B n t:=rpow_pos_of_pos (pos T.1.le T.2) _
  have W:0<anchorMode n t:=anchored_positive N T
  have D : ((1+n*t)*(B n t)^2+(n*t-1))=wr n*B n t*anchorMode n t:=by
    unfold anchorMode U;rw [reciprocal_power n T]
    field_simp [(wr_pos N).ne', V.ne'] <;>ring
  have E : 0<((1+n*t)*(B n t)^2+(n*t-1)):=by rw [D];exact mul_pos (mul_pos (wr_pos N) V) W
  apply (div_eq_div_iff W.ne' (mul_pos T.1 E).ne').mpr
  rw [D]
  have H:anchorFlux n t*wr n*B n t*t=n*((n-t)-(n+t)*(B n t)^2):=by
    unfold anchorFlux J;rw [reciprocal_power n T]
    field_simp [T.1.ne',(wr_pos N).ne',V.ne'] <;>ring
  linear_combination anchorMode n t*H

theorem actual_B_axis_zero {n : ℝ} (N : 0<n):
    Tendsto (B n) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have H:=(B_axis_continuous N).continuousWithinAt.tendsto (s:=Iio (1:ℝ))
  have E:B n 1=0:=by unfold B ratio;norm_num [Real.zero_rpow (half_pos N).ne']
  rwa [E] at H

theorem anchor_flux_ratio_axis {n : ℝ} (N : 1<n):
    Tendsto (fun t=>anchorFlux n t/anchorMode n t) (𝓝[<] (1:ℝ)) (𝓝 n) := by
  let f:=fun t:ℝ=>n*((n-t)-(n+t)*(B n t)^2)/(t*((1+n*t)*(B n t)^2+(n*t-1)))
  have B0:=B_axis_continuous (show 0<n by linarith only [N])
  have Z:B n 1=0:=by unfold B ratio;norm_num [Real.zero_rpow (show n/2≠0 by linarith only [N])]
  have F:ContinuousAt f 1:=by
    unfold f
    fun_prop (disch:=rw [Z];simp;exact (sub_pos.mpr N).ne')
  have E:f 1=n:=by unfold f;rw [Z];simp;field_simp [(sub_pos.mpr N).ne']
  have H:=F.continuousWithinAt.tendsto (s:=Iio (1:ℝ));rw [E] at H
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t T
  exact (anchor_flux_ratio_exact N T).symm

theorem regular_mode_B_ratio {n : ℝ}:
    Tendsto (fun t=>U n t/B n t) (𝓝[<] (1:ℝ)) (𝓝 (1+n)) := by
  have H:Continuous (fun t:ℝ=>1+n*t):=by fun_prop
  have J:=H.continuousAt.continuousWithinAt.tendsto (x:=(1:ℝ)) (s:=Iio (1:ℝ))
  rw [mul_one] at J
  apply J.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t T
  have V:B n t≠0:=(rpow_pos_of_pos (pos T.1.le T.2) _).ne'
  apply (eq_div_iff V).mpr;unfold U;ring

theorem regular_flux_B_ratio {n : ℝ}:
    Tendsto (fun t=>J n t/B n t) (𝓝[<] (1:ℝ)) (𝓝 (-n*(n+1))) := by
  have H:ContinuousAt (fun t:ℝ=> -n*((n+t)/t)) 1:=by fun_prop (disch:=norm_num)
  have V:=H.continuousWithinAt.tendsto (s:=Iio (1:ℝ));rw [div_one] at V
  apply V.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t T
  have B0:B n t≠0:=(rpow_pos_of_pos (pos T.1.le T.2) _).ne'
  apply (eq_div_iff B0).mpr;unfold J;ring

theorem weighted_axis_height_B {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : EndpointWeightedSource n j):
    Tendsto (fun t=>response n j t/B n t) (𝓝[<] (1:ℝ))
      (𝓝 (-fromRim n j 1*(1+n))) := by
  apply ((weighted_axis_response_scaled N S).mul (regular_mode_B_ratio (n:=n))).congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t T
  field_simp [(axis_mode_positive N ⟨T.1.le,T.2⟩).ne'] <;>ring

theorem weighted_axis_tail_flux_B_zero {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : EndpointWeightedSource n j):
    Tendsto (fun t=>anchorFlux n t*toAxis n j t/B n t) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have A:=((anchor_flux_ratio_axis N).mul (weighted_axis_tail_scaled_zero N S)).mul (regular_mode_B_ratio (n:=n))
  rw [mul_zero,zero_mul] at A
  apply A.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t T
  field_simp [(anchored_positive N T).ne',(axis_mode_positive N ⟨T.1.le,T.2⟩).ne'] <;>ring

theorem weighted_axis_flux_B {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : EndpointWeightedSource n j):
    Tendsto (fun t=>responseFlux n j t/B n t) (𝓝[<] (1:ℝ)) (𝓝 (n*(n+1)*fromRim n j 1)) := by
  have H:=(((regular_flux_B_ratio (n:=n)).neg.mul (endpoint_closed_axis_limit (weighted_coeff_closed_cont S).1)).sub
    (weighted_axis_tail_flux_B_zero N S))
  rw [sub_zero,show -(-n*(n+1))=n*(n+1) by ring] at H
  apply H.congr
  intro t;unfold responseFlux;ring

#print axioms weighted_axis_height_B
#print axioms weighted_axis_flux_B
end AdS4CFT3.DiskQES.Angular
