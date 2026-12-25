import AdS4CFT3.DiskQESAngularCubicSourceRimBounds

/-!
# Actual UV decay of the generated n and 3n cubic sources

The differentiated flux formula and exact response jets imply
sourceOne(t)/t³→−3v₀³/2 and sourceThree(t)/t³→−v₀³/2.
These are genuine source limits including the angular divergence,
not formal series coefficients. In particular the generated
sources need not vanish near the rim, but have controlled
cubic decay suitable for the split weighted Green inversion.
-/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic Renyi.Disk AnnularRT

theorem source_current_times_depth_limit {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (J : InteriorSource j):
    Tendsto (fun t:ℝ=>t*(n^2*w t*response n j t+j t)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have U:=exact_response_cubic_rim N J
  have X:Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have A:=((U.mul (X.pow 2)).const_mul (n^2)).div rim_ang_limit one_ne_zero
  norm_num at A
  have B:=X.mul (J.continuous.continuousAt.continuousWithinAt.tendsto (x:=0) (s:=Ioi (0:ℝ)))
  rw [zero_mul] at B
  have H:=A.add B;rw [zero_add] at H
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
  change n^2*(response n j t/t^3*t^2)/ang t+t*j t=_
  unfold ang w;field_simp [T.1.ne',(gap T.1.le T.2).ne'] <;>ring

theorem leading_flux_rim {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (J : InteriorSource j):
    Tendsto (fun t=>radialWeight t*responseSlope n j t) (𝓝[>] (0:ℝ)) (𝓝 (-toAxis n j 0)) := by
  apply (response_flux_rim N J).congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
  rw [←response_current n J T,(response_deriv n J T).deriv,(weights_agree t).1]

theorem generated_sources_uv {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (J : InteriorSource j):
    Tendsto (fun t=>sourceOne n (response n j) (responseSlope n j) t/t^3)
      (𝓝[>] (0:ℝ)) (𝓝 ((3/2)*(toAxis n j 0)^3)) ∧
    Tendsto (fun t=>sourceThree n (response n j) (responseSlope n j) t/t^3)
      (𝓝[>] (0:ℝ)) (𝓝 ((1/2)*(toAxis n j 0)^3)) := by
  have A:=actual_radial_energy_rim N J
  have B:=actual_angular_energy_rim N J
  have A1:=actual_radial_energy_slope_rim N J
  have B1:=actual_angular_energy_slope_rim N J
  have J0:=source_current_times_depth_limit N J
  have P:=leading_flux_rim N J
  have U:=exact_response_cubic_rim N J
  have X:Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have F1:=((J0.mul ((A.const_mul 3).add B)).add (P.mul ((A1.const_mul 3).add B1))).neg.div_const 8
  have G1:=((((U.mul (A.add (B.const_mul 3))).mul (X.pow 2)).const_mul (n^2)).div rim_ang_limit one_ne_zero).div_const 8
  have F3:=((J0.mul (A.sub B)).add (P.mul (A1.sub B1))).neg.div_const 8
  have G3:=((((U.mul (A.sub B)).mul (X.pow 2)).const_mul (3*n^2)).div rim_ang_limit one_ne_zero).div_const 8
  have H1:=F1.add G1
  have H3:=F3.add G3
  have E1 : -(0*(3*(toAxis n j 0)^2+0)+(-toAxis n j 0)*(3*(4*(toAxis n j 0)^2)+0))/8+
      n^2*((-toAxis n j 0/3)*((toAxis n j 0)^2+3*0)*(0:ℝ)^2)/1/8=
      (3/2)*(toAxis n j 0)^3:=by ring
  have E3 : -(0*((toAxis n j 0)^2-0)+(-toAxis n j 0)*(4*(toAxis n j 0)^2-0))/8+
      3*n^2*((-toAxis n j 0/3)*((toAxis n j 0)^2-0)*(0:ℝ)^2)/1/8=
      (1/2)*(toAxis n j 0)^3:=by ring
  rw [E1] at H1
  rw [E3] at H3
  constructor
  · apply H1.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
    rw [(generated_cubic_source_jet N J T).1]
    unfold angOne angularWeight
    change -(t*(n^2*w t*response n j t+j t)*(3*(modeRadialEnergy (responseSlope n j) t/t^4)+
      modeAngularEnergy n (response n j) t/t^4)+radialWeight t*responseSlope n j t*
      (3*(radialEnergySlope n j t/t^3)+angularEnergySlope n j t/t^3))/8+
      n^2*(response n j t/t^3*(modeRadialEnergy (responseSlope n j) t/t^4+
        3*(modeAngularEnergy n (response n j) t/t^4))*t^2)/ang t/8=_
    field_simp [T.1.ne',(ang_pos T).ne'] <;>ring
  · apply H3.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
    rw [(generated_cubic_source_jet N J T).2]
    unfold angThree angularWeight
    change -(t*(n^2*w t*response n j t+j t)*(modeRadialEnergy (responseSlope n j) t/t^4-
      modeAngularEnergy n (response n j) t/t^4)+radialWeight t*responseSlope n j t*
      (radialEnergySlope n j t/t^3-angularEnergySlope n j t/t^3))/8+
      3*n^2*(response n j t/t^3*(modeRadialEnergy (responseSlope n j) t/t^4-
        modeAngularEnergy n (response n j) t/t^4)*t^2)/ang t/8=_
    field_simp [T.1.ne',(ang_pos T).ne'] <;>ring

#print axioms generated_sources_uv
end AdS4CFT3.DiskQES.Angular
