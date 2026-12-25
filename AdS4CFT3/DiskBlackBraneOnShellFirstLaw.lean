import AdS4CFT3.DiskBlackBraneContinuousResponse

/-!
# Exact mass- and radius-response first law on every thermal disk

Convex support bounds control finite differences, while the actual
renormalized endpoint charge varies continuously. Together they give
the on-shell derivative without assuming differentiability of the
extremizing profile. The result equals the integrated *partial*
derivative of the original area density, not a formally substituted
envelope identity.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

theorem logArea_d (x : ℝ) : HasDerivAt logArea (logResponse x) x := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have T : Tendsto logResponse (𝓝[≠] x) (𝓝 (logResponse x)) :=
    (logResponse_continuous.tendsto x).mono_left nhdsWithin_le_nhds
  have a := (tendsto_const_nhds (x:=logResponse x)).min T
  have b := (tendsto_const_nhds (x:=logResponse x)).max T
  rw [min_self] at a; rw [max_self] at b
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' a b
  · filter_upwards [self_mem_nhdsWithin] with y hy
    rw [_root_.slope_def_field]; exact (secant_between (show y≠x from hy)).1
  · filter_upwards [self_mem_nhdsWithin] with y hy
    rw [_root_.slope_def_field]; exact (secant_between (show y≠x from hy)).2

def physicalSensitivity (m : ℝ) := sensitivity m (physicalDisk m).1 (physicalDisk m).2

theorem response_eq_bulk (θ : ℝ) : logResponse θ=3*expMass θ*physicalSensitivity (expMass θ) := by
  unfold logResponse boundaryMomentum physicalSensitivity; ring

theorem inverse_expMass {m : ℝ} (hm : 0<m) : expMass (log m/3)=m := by
  unfold expMass; rw [show 3*(log m/3)=log m by ring,exp_log hm]

theorem onShellArea_mass_deriv {m : ℝ} (hm : 0<m) : HasDerivAt onShellArea (physicalSensitivity m) m := by
  let θ := log m/3
  have D := (logArea_d θ).comp m ((hasDerivAt_log hm.ne').div_const 3)
  apply D.congr_of_eventuallyEq ?_ |>.congr_deriv
  · change logResponse (log m/3)*(m⁻¹/3)=physicalSensitivity m
    rw [response_eq_bulk,inverse_expMass hm]
    field_simp [hm.ne']
  · filter_upwards [eventually_gt_nhds hm] with y hy
    change onShellArea y=onShellArea (expMass (log y/3))
    rw [inverse_expMass hy]

theorem onShellArea_first_law {m : ℝ} (hm : 0<m) {u p : ℝ→ℝ} (E : Extremal m u p) :
    3*m*deriv onShellArea m= -boundaryMomentum m u p := by
  rw [←extremal_boundaryMomentum_eq (physical_disk_regular hm.le) E hm.le,(onShellArea_mass_deriv hm).deriv]
  unfold physicalSensitivity boundaryMomentum; ring

theorem onShellArea_mass_positive {m : ℝ} (hm : 0<m) : 0<deriv onShellArea m := by
  rw [(onShellArea_mass_deriv hm).deriv]
  exact sensitivity_pos (physical_disk_regular hm.le) hm.le

theorem physicalSensitivity_contAt {m : ℝ} (hm : 0<m) : ContinuousAt physicalSensitivity m := by
  have l : ContinuousAt (fun y:ℝ=>log y/3) m := (continuousAt_log hm.ne').div_const _
  have R := logResponse_continuous.continuousAt.comp (x:=m) l
  have J := R.div ((continuousAt_const (y:=(3:ℝ))).mul continuousAt_id) (mul_ne_zero (show (3:ℝ)≠0 by norm_num) hm.ne')
  apply J.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hm] with y hy
  change physicalSensitivity y=logResponse (log y/3)/(3*y)
  rw [response_eq_bulk,inverse_expMass hy]
  field_simp [hy.ne']

theorem onShellArea_deriv_continuous : ContinuousOn (deriv onShellArea) (Ioi 0) := by
  apply (show ContinuousOn physicalSensitivity (Ioi 0) from fun _ h=>(physicalSensitivity_contAt h).continuousWithinAt).congr
  exact fun _ h=>(onShellArea_mass_deriv h).deriv

theorem disk_radius_first_law {L G M R : ℝ} (hM : 0<M) (hR : 0<R) :
    HasDerivAt (fun r=>onShellEntropy L G (M*r^3))
      ((2*π*L^2/(4*G))*(3*M*R^2*physicalSensitivity (M*R^3))) R := by
  have m0 := mul_pos hM (pow_pos hR 3)
  have a := (onShellArea_mass_deriv m0).comp R (((hasDerivAt_id' R).fun_pow 3).const_mul M)
  apply ((a.sub_const 1).const_mul (2*π*L^2/(4*G))).congr_deriv
  ring

#print axioms onShellArea_mass_deriv
#print axioms onShellArea_first_law
#print axioms disk_radius_first_law
end AdS4CFT3.DiskThermal.BlackBrane
