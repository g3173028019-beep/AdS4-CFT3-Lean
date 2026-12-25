import AdS4CFT3.DiskQESAngularCubicSourceJets

/-!
# Exact removal of the potential 3n axial resonance

In the exterior of a compact source, the actual regular Jacobi
branch is u=c U_n, v=c vel_n. Its two geometric energies differ
by −c²n² B_n²(1+2nt+t²), one additional gap power relative to
the individual energies. The leading radial and angular third
harmonic divergences then cancel their apparent inverse-gap
singularity. The resulting source is B_n³ times a regular rational
coefficient at t=1, not B_n³/(1−t²). Thus multiplication by the
3n singular companion is integrable at the physical axis.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic Renyi.Disk AnnularRT

def axisPoly (n t : ℝ) := 1+2*n*t+t^2
def axisF (n t : ℝ) := (n+t)/t*axisPoly n t
def axisF' (n t : ℝ) := -n/t^2+3*n+2*t

theorem regular_third_energy_difference (n c : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    modeRadialEnergy (fun x=>c*vel n x) t-modeAngularEnergy n (fun x=>c*U n x) t=
      -c^2*n^2*(B n t)^2*axisPoly n t := by
  unfold modeRadialEnergy modeAngularEnergy ang vel U axisPoly
  field_simp [(gap T.1.le T.2).ne'] <;>ring

theorem regular_third_radial_flux (n c : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    radThree n (fun x=>c*U n x) (fun x=>c*vel n x) t=
      -(c^3*n^3/8)*axisF n t*(B n t)^3 := by
  unfold radThree
  rw [regular_third_energy_difference n c T]
  unfold radialWeight ang vel axisF
  field_simp [T.1.ne',(gap T.1.le T.2).ne'] <;>ring

theorem regular_third_angular_flux (n c : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    angThree n (fun x=>c*U n x) (fun x=>c*vel n x) t=
      -(c^3*n^3/8)*(1+n*t)*axisPoly n t/(t^2*(1-t^2))*(B n t)^3 := by
  unfold angThree
  rw [regular_third_energy_difference n c T]
  unfold angularWeight ang U;ring

theorem axisF_d (n : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt (axisF n) (axisF' n t) t := by
  have D:=(hasDerivAt_id' t)
  have A:HasDerivAt (axisPoly n) (2*n+2*t) t:=by
    unfold axisPoly;convert (((D.const_mul (2*n)).const_add 1).fun_add (D.fun_pow 2)) using 1 <;>ring
  unfold axisF axisF' axisPoly
  apply (((D.const_add n).fun_div D T.1.ne').fun_mul A).congr_deriv
  field_simp [T.1.ne'] <;> simp only [axisPoly] <;>ring

theorem regular_third_source_exact (n c : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    sourceThree n (fun x=>c*U n x) (fun x=>c*vel n x) t=
      -(c^3*n^3/8)*(axisF' n t+3*n*axisPoly n t/t^2)*(B n t)^3 := by
  have D := (((axisF_d n T).fun_mul ((BD n T.1.le T.2).fun_pow 3)).const_mul (-(c^3*n^3/8)))
  have H : deriv (radThree n (fun x=>c*U n x) (fun x=>c*vel n x)) t =
      deriv (fun x=> -(c^3*n^3/8)*(axisF n x*(B n x)^3)) t := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    rw [regular_third_radial_flux n c X];ring
  unfold sourceThree;rw [H,D.deriv,regular_third_angular_flux n c T]
  unfold axisF
  field_simp [T.1.ne',(gap T.1.le T.2).ne'] <;>ring

#print axioms regular_third_source_exact
end AdS4CFT3.DiskQES.Angular
