import AdS4CFT3.DiskBlackBraneAsymptoticCharge

/-!
# Measured UV response at the vacuum and horizon ends

The very same static black-brane disk has vacuum mass susceptibility
1/8 and horizon response m^(1/3) dΔA/dm → 1/3. In physical units,
both S/(πR²) and (dS/dR)/(2πR) tend to the horizon entropy density.
The latter is not inferred by formally differentiating an asymptotic
remainder without derivative control.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

theorem expMass_hot : Tendsto expMass atTop atTop :=
  tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<3))

theorem expMass_cold : Tendsto expMass atBot (𝓝[>] 0) :=
  tendsto_exp_atBot_nhdsGT.comp (tendsto_id.const_mul_atBot (by norm_num : (0:ℝ)<3))

theorem expMass_scaling (x : ℝ) : (expMass x)^(2/3:ℝ)=exp (2*x) := by
  rw [rpow_def_of_pos (expMass_pos _)]
  unfold expMass; rw [log_exp]; congr 1; ring

theorem hot_log_charge : Tendsto (fun x=>logResponse x/exp (2*x)) atTop (𝓝 1) := by
  have A := physical_horizon_area.comp expMass_hot
  have H : Tendsto (fun x=>logArea x/exp (2*x)) atTop (𝓝 (1/2:ℝ)) := A.congr (fun x=>by
    change onShellArea (expMass x)/(expMass x)^(2/3:ℝ)=_; rw [expMass_scaling]; rfl)
  have lim := canonical_response_asymptotic (fun h=>tendsto_atTop_add_const_right _ h tendsto_id) H
  norm_num at lim; exact lim

theorem cold_log_charge : Tendsto (fun x=>logResponse x/expMass x) atBot (𝓝 (3/8:ℝ)) := by
  have A : Tendsto (fun x=>logArea x/exp (3*x)) atBot (𝓝 (1/8:ℝ)) := onShellArea_first.comp expMass_cold
  have lim := canonical_response_asymptotic (fun h=>tendsto_atBot_add_const_right _ h tendsto_id) A
  simpa only [expMass,show (1/8:ℝ)*3=3/8 by norm_num] using lim

def ultravioletResponse (m : ℝ) := -boundaryMomentum m (physicalDisk m).1 (physicalDisk m).2

theorem uv_response_eq {m : ℝ} (hm : 0<m) : ultravioletResponse m=3*m*deriv onShellArea m :=
  (onShellArea_first_law hm (physical_disk_regular hm.le)).symm

theorem logResponse_at_mass {m : ℝ} (hm : 0<m) : logResponse (log m/3)=ultravioletResponse m := by
  unfold logResponse ultravioletResponse; rw [inverse_expMass hm]

theorem hot_uv_response :
    Tendsto (fun m=>ultravioletResponse m/m^(2/3:ℝ)) atTop (𝓝 1) := by
  have A := hot_log_charge.comp (tendsto_log_atTop.atTop_div_const (by norm_num : (0:ℝ)<3))
  apply A.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with m hm
  change logResponse (log m/3)/exp (2*(log m/3))=_
  rw [logResponse_at_mass hm,←expMass_scaling,inverse_expMass hm]

theorem cold_uv_response :
    Tendsto (fun m=>ultravioletResponse m/m) (𝓝[>] 0) (𝓝 (3/8:ℝ)) := by
  have A := cold_log_charge.comp (tendsto_log_nhdsGT_zero.atBot_div_const (by norm_num : (0:ℝ)<3))
  apply A.congr'
  filter_upwards [self_mem_nhdsWithin] with m h
  change logResponse (log m/3)/expMass (log m/3)=_
  rw [logResponse_at_mass h,inverse_expMass h]

theorem vacuum_susceptibility :
    Tendsto (deriv onShellArea) (𝓝[>] 0) (𝓝 (1/8:ℝ)) := by
  have A := cold_uv_response.div_const 3
  norm_num at A
  apply A.congr'
  filter_upwards [self_mem_nhdsWithin] with m h
  have hm : 0<m := h
  change ultravioletResponse m/m/3=_
  rw [uv_response_eq hm]; field_simp [hm.ne']

theorem horizon_susceptibility :
    Tendsto (fun m=>m^(1/3:ℝ)*deriv onShellArea m) atTop (𝓝 (1/3:ℝ)) := by
  apply (hot_uv_response.div_const 3).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with m hm
  change ultravioletResponse m/m^(2/3:ℝ)/3=_
  rw [uv_response_eq hm]
  have P : m^(1/3:ℝ)*m^(2/3:ℝ)=m := by rw [←rpow_add hm]; norm_num
  field_simp [(rpow_pos_of_pos hm (2/3:ℝ)).ne']; linear_combination -(deriv onShellArea m)*P

theorem thermal_entropy_perimeter_response {L G M : ℝ} (hM : 0<M) (hG : 0<G) :
    Tendsto (fun R=>deriv (fun r=>onShellEntropy L G (M*r^3)) R/(2*π*R))
      atTop (𝓝 (L^2*M^(2/3:ℝ)/(4*G))) := by
  have large : Tendsto (fun R:ℝ=>M*R^3) atTop atTop :=
    (tendsto_pow_atTop (by decide : 3≠0)).const_mul_atTop hM
  let C := L^2*M^(2/3:ℝ)/(4*G)
  have H := (hot_uv_response.comp large).const_mul C
  rw [mul_one] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  have mp := mul_pos hM (pow_pos hR 3)
  have powR : (M*R^3)^(2/3:ℝ)=M^(2/3:ℝ)*R^2 := by
    rw [mul_rpow hM.le (pow_nonneg hR.le _),←rpow_natCast_mul hR.le]; norm_num
  change C*(ultravioletResponse (M*R^3)/(M*R^3)^(2/3:ℝ))=_
  rw [uv_response_eq mp,(onShellArea_mass_deriv mp).deriv,powR,(disk_radius_first_law hM hR).deriv]
  unfold C
  field_simp [hG.ne',pi_ne_zero,hR.ne',(rpow_pos_of_pos hM (2/3:ℝ)).ne'] <;> ring

#print axioms vacuum_susceptibility
#print axioms horizon_susceptibility
#print axioms thermal_entropy_perimeter_response
end AdS4CFT3.DiskThermal.BlackBrane
