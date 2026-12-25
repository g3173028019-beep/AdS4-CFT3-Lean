import AdS4CFT3.DiskQESAngularCubicSourceJets

/-!
# Actual UV asymptotics of the radial and angular geometric factors

For the smooth normalized Green response with slope coefficient
v₀=-∫U_n j, A=(1−t²)u′² has A/t⁴→v₀² and A′/t³→4v₀².
B=n²u²/(1−t²) and B′ are subleading in these same scaled limits.
These derivative-level limits are the prefactors of the genuine
generated n/3n cubic forcing; no formal differentiation of an
asymptotic expansion is used.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem rim_ang_limit : Tendsto ang (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have C:Continuous ang:=by unfold ang;fun_prop
  have H:=C.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ))
  simpa [ang] using H

theorem actual_radial_energy_rim {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (J : InteriorSource j):
    Tendsto (fun t:ℝ=>modeRadialEnergy (responseSlope n j) t/t^4)
      (𝓝[>] (0:ℝ)) (𝓝 ((toAxis n j 0)^2)) := by
  have H:=rim_ang_limit.mul ((response_slope_rim_asymptotic N J).pow 2)
  rw [one_mul,neg_sq] at H
  apply H.congr';filter_upwards [self_mem_nhdsWithin] with t (T:0<t)
  unfold modeRadialEnergy
  field_simp [T.ne'] <;>ring

theorem actual_angular_energy_rim {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (J : InteriorSource j):
    Tendsto (fun t:ℝ=>modeAngularEnergy n (response n j) t/t^4)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have X:Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have H:=(((exact_response_cubic_rim N J).pow 2).mul (X.pow 2)).const_mul (n^2)
  norm_num at H
  have D:=H.div rim_ang_limit one_ne_zero;rw [zero_div] at D
  apply D.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
  change n^2*((response n j t/t^3)^2*t^2)/ang t=modeAngularEnergy n (response n j) t/t^4
  unfold modeAngularEnergy;field_simp [T.1.ne',(ang_pos T).ne'] <;>ring

theorem actual_radial_energy_slope_rim {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (J : InteriorSource j):
    Tendsto (fun t:ℝ=>radialEnergySlope n j t/t^3)
      (𝓝[>] (0:ℝ)) (𝓝 (4*(toAxis n j 0)^2)) := by
  have V:=response_slope_rim_asymptotic N J
  have D:=actual_second_slope_rim N J
  have X:Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have A:=((X.pow 2).mul (V.pow 2)).const_mul (-2)
  have B:=((rim_ang_limit.mul V).mul D).const_mul 2
  have E:=A.add B
  norm_num at E
  have E0 : 2*(-toAxis n j 0)*(-2*toAxis n j 0)=4*(toAxis n j 0)^2:=by ring
  -- Use the explicit limiting constants, avoiding any sign changes
  -- from a generic normalization of Tendsto of negated functions.
  have L:(-2*(0:ℝ)^2*(-toAxis n j 0)^2+2*(1*(-toAxis n j 0)*(-2*toAxis n j 0)))=
      4*(toAxis n j 0)^2:=by ring
  have F:=A.add B
  change Tendsto (fun t:ℝ=> -2*(t^2*(responseSlope n j t/t^2)^2)+
    2*(ang t*(responseSlope n j t/t^2)*(deriv (responseSlope n j) t/t))) _
    (𝓝 (-2*((0:ℝ)^2*(-toAxis n j 0)^2)+2*(1*(-toAxis n j 0)*(-2*toAxis n j 0)))) at F
  have L2 : -2*((0:ℝ)^2*(-toAxis n j 0)^2)+2*(1*(-toAxis n j 0)*(-2*toAxis n j 0))=
      4*(toAxis n j 0)^2:=by ring
  rw [L2] at F
  apply F.congr'
  filter_upwards [self_mem_nhdsWithin] with t (T:0<t)
  unfold radialEnergySlope
  field_simp [T.ne'] <;>ring

theorem actual_angular_energy_slope_rim {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (J : InteriorSource j):
    Tendsto (fun t:ℝ=>angularEnergySlope n j t/t^3) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have U:=exact_response_cubic_rim N J
  have V:=response_slope_rim_asymptotic N J
  have X:Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have A:=(((U.mul V).mul (X.pow 2)).mul rim_ang_limit).const_mul 2
  have B:=((U.pow 2).mul (X.pow 4)).const_mul 2
  have H:=((A.add B).const_mul (n^2)).div (rim_ang_limit.pow 2) (by norm_num)
  norm_num at H
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
  change n^2*(2*(response n j t/t^3*(responseSlope n j t/t^2)*t^2*ang t)+
    2*((response n j t/t^3)^2*t^4))/(ang t)^2=angularEnergySlope n j t/t^3
  unfold angularEnergySlope;field_simp [T.1.ne',(ang_pos T).ne'] <;>ring

#print axioms actual_radial_energy_slope_rim
#print axioms actual_angular_energy_slope_rim
end AdS4CFT3.DiskQES.Angular
