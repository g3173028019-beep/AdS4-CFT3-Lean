import AdS4CFT3.DiskQESDipoleWeightedAxisResponse

/-!
# Exceptional noncompact dipole energy and physical UV trace

Unlike modes n>1, the true dipole energy density tends to the
nonzero finite value 2(fromRim(1))² at its physical axis. Its
height and current still vanish there. The real rim current and
cubic trace follow from the split weighted integrals, and the
full finite energy is proved by changing only the endpoint
representatives; we do not falsely state that the dipole energy
vanishes at the axis or use the degenerate generic normalization.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Dipole
open AnnularRT

theorem dipole_weighted_rim_height_zero {j : ℝ→ℝ} (S : EndpointDipoleSource j):
    Tendsto (response j) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have R:ContinuousAt rimMode 0:=(rim_deriv (show (0:ℝ)∈Ico 0 1 by norm_num)).continuousAt
  have H:=R.continuousWithinAt.tendsto (s:=Ioi (0:ℝ))
  have Z:rimMode 0=0:=by simp [rimMode,seed,axisMode]
  rw [Z] at H
  have A:=Angular.endpoint_closed_rim_limit (dipole_weighted_coeff_cont S).1
  have E:fromRim j 0=0:=by simp [fromRim]
  rw [E] at A
  have B:=Angular.endpoint_closed_rim_limit (dipole_weighted_coeff_cont S).2
  have L:=(dipole_axis_mode_rim_one.neg.mul A).sub (H.mul B)
  norm_num at L
  apply L.congr;intro t;unfold response;ring

theorem dipole_rim_flux_one:Tendsto rimFlux (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have C:Continuous ang:=by unfold ang;fun_prop
  have G:=C.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ))
  norm_num [ang] at G
  have H:=G.mul dipole_rim_slope_quadratic;rw [one_mul] at H
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
  rw [←rim_current T];unfold radialWeight;ring

theorem dipole_scaled_axis_flux_rim :
    Tendsto (fun t=>t*axisFlux t) (𝓝[>] (0:ℝ)) (𝓝 (-1)) := by
  apply dipole_axis_mode_rim_one.neg.congr'
  filter_upwards [self_mem_nhdsWithin] with t (T:0<t)
  unfold axisFlux;field_simp [T.ne']

theorem dipole_weighted_rim_flux {j : ℝ→ℝ} (S : EndpointDipoleSource j):
    Tendsto (responseFlux j) (𝓝[>] (0:ℝ)) (𝓝 (-toAxis j 0)) := by
  have A:=((dipole_scaled_axis_flux_rim.mul (Angular.weighted_primitive_rim_small S.rimRim))).neg
  rw [mul_zero,neg_zero] at A
  have B:=dipole_rim_flux_one.mul (Angular.endpoint_closed_rim_limit (dipole_weighted_coeff_cont S).2)
  rw [one_mul] at B
  have H:=A.sub B;rw [zero_sub] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with t (T:0<t)
  unfold responseFlux fromRim;field_simp [T.ne'] <;>ring

theorem dipole_weighted_rim_slope {j : ℝ→ℝ} (S : EndpointDipoleSource j):
    Tendsto (fun t=>responseSlope j t/t^2) (𝓝[>] (0:ℝ)) (𝓝 (-toAxis j 0)) := by
  have C:Continuous ang:=by unfold ang;fun_prop
  have A:=C.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ));norm_num [ang] at A
  have H:=(dipole_weighted_rim_flux S).div A one_ne_zero;rw [div_one] at H
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
  have E:=dipole_response_current (endpoint_dipole_split S) T
  rw [(dipole_response_deriv (endpoint_dipole_split S) T).deriv] at E
  change responseFlux j t/ang t=responseSlope j t/t^2
  rw [←E];unfold radialWeight ang
  field_simp [T.1.ne',(gap_positive ⟨T.1.le,T.2⟩).ne'] <;>ring

theorem dipole_weighted_rim_cubic_height {j : ℝ→ℝ} (S : EndpointDipoleSource j):
    Tendsto (fun t=>response j t/t^3) (𝓝[>] (0:ℝ)) (𝓝 (-toAxis j 0/3)) := by
  have H:=(dipole_weighted_rim_slope S).div_const 3
  have V:Tendsto (fun t=>responseSlope j t/(3*t^2)) (𝓝[>] (0:ℝ)) (𝓝 (-toAxis j 0/3)):=by
    apply H.congr;intro t;ring
  have G:Continuous (fun t:ℝ=>t^3):=by fun_prop
  have G0:=G.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ));norm_num at G0
  apply HasDerivAt.lhopital_zero_right_on_Ioo (b:=1) (by norm_num)
    (fun t T=>dipole_response_deriv (endpoint_dipole_split S) T) _ _
    (dipole_weighted_rim_height_zero S) G0 V
  · intro t T;convert (hasDerivAt_id' t).fun_pow 3 using 1 <;>norm_num
  · intro t T;exact mul_ne_zero (by norm_num) (pow_ne_zero _ T.1.ne')

def responseEnergy (j : ℝ→ℝ) (t : ℝ) :=
  radialWeight t*(responseSlope j t)^2+angularWeight t*(response j t)^2

theorem dipole_energy_rim_limit {j : ℝ→ℝ} (S : EndpointDipoleSource j):
    Tendsto (responseEnergy j) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have V:=dipole_weighted_rim_slope S
  have H:=dipole_weighted_rim_cubic_height S
  have X:Tendsto (fun t:ℝ=>t) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have C:Continuous (fun t:ℝ=>1-t^2):=by fun_prop
  have G:=C.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ));norm_num at G
  have A:=((G.mul (X.pow 2)).mul (V.pow 2));norm_num at A
  have B:=(((X.pow 4).mul (H.pow 2)).div G one_ne_zero);norm_num at B
  have L:=A.add B;rw [zero_add] at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
  change (1-t^2)*t^2*(responseSlope j t/t^2)^2+t^4*(response j t/t^3)^2/(1-t^2)=responseEnergy j t
  unfold responseEnergy radialWeight angularWeight ang
  field_simp [T.1.ne',(gap_positive ⟨T.1.le,T.2⟩).ne'] <;>ring

theorem dipole_energy_axis_limit {j : ℝ→ℝ} (S : EndpointDipoleSource j):
    Tendsto (responseEnergy j) (𝓝[<] (1:ℝ)) (𝓝 (2*(fromRim j 1)^2)) := by
  have X:Tendsto (fun t:ℝ=>t) (𝓝[<] (1:ℝ)) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
  have A:=(X.pow 2).mul ((dipole_weighted_axis_flux_scaled S).pow 2)
  have B:=((dipole_weighted_axis_height_scaled S).pow 2).div (X.pow 2) (by norm_num)
  norm_num at A B
  have H:=A.add B;rw [show (fromRim j 1)^2+(fromRim j 1)^2=2*(fromRim j 1)^2 by ring] at H
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t T
  have P:=dipole_response_current (endpoint_dipole_split S) T
  rw [(dipole_response_deriv (endpoint_dipole_split S) T).deriv] at P
  have V:=axis_positive ⟨T.1.le,T.2⟩
  change t^2*(responseFlux j t/axisMode t)^2+(response j t/axisMode t)^2/t^2=responseEnergy j t
  rw [←P]
  unfold responseEnergy radialWeight angularWeight ang
  rw [←axis_square ⟨T.1.le,T.2⟩]
  field_simp [V.ne',T.1.ne'] <;>ring

theorem dipole_weighted_energy_integrable {j : ℝ→ℝ} (S : EndpointDipoleSource j):
    IntervalIntegrable (responseEnergy j) volume 0 1 := by
  apply Angular.finite_endpoint_integrable _ (dipole_energy_rim_limit S) (dipole_energy_axis_limit S)
  intro t T
  have A:ContinuousAt (response j) t:=(dipole_response_deriv (endpoint_dipole_split S) T).continuousAt
  have B:ContinuousAt (responseSlope j) t:=(actual_dipole_slope_diff (endpoint_dipole_split S) T).continuousAt
  have P:ContinuousAt radialWeight t:=(dipole_radial_weight_deriv T).continuousAt
  have D:ContinuousAt ang t:=by unfold ang;fun_prop
  have X:ContinuousAt (fun t:ℝ=>t^2) t:=continuousAt_id.pow 2
  have W:ContinuousAt angularWeight t:=by
    unfold angularWeight
    exact continuousAt_const.div (X.mul D) (mul_ne_zero (pow_ne_zero 2 T.1.ne') (ang_pos T).ne')
  exact ((P.mul (B.pow 2)).add (W.mul (A.pow 2))).continuousWithinAt

#print axioms dipole_energy_axis_limit
#print axioms dipole_weighted_energy_integrable
end AdS4CFT3.DiskQES.Dipole
