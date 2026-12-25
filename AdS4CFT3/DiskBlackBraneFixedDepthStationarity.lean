import AdS4CFT3.DiskBlackBranePulledEuler
import AdS4CFT3.DiskBlackBraneTerminalTilt

/-!
# The proper-depth Euler equation on the genuine finite-temperature RT disk

A sphere ray is not an independent radial coordinate: both the inverse
cutoff map and its Jacobian are identified with the dimensional height.
Reparametrizing the polar variational identity then gives stationarity in
fixed-depth gauge at every interior point of every physical thermal disk.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

def rayAtDepth (M R z : ℝ) := physicalCutParameter (M*R^3) (z/R)
def depthJac (M R z : ℝ) :=
  let t := rayAtDepth M R z
  heightJac R ((physicalDisk (M*R^3)).1 t) t ((physicalDisk (M*R^3)).2 t)

theorem normalized_depth_open {M R z : ℝ} (hR : 0<R) (hz : z∈Ioo (0:ℝ) (capDepth M R)) :
    z/R∈Ioo (0:ℝ) (diskHeight (M*R^3) 1) :=
  ⟨div_pos hz.1 hR,(div_lt_iff₀ hR).mpr (hz.2.trans_eq (mul_comm R _))⟩

theorem rayAtDepth_interior {M R z : ℝ} (hM : 0≤M) (hR : 0<R) (hz : z∈Ioo (0:ℝ) (capDepth M R)) :
    rayAtDepth M R z∈Ioo (0:ℝ) 1 :=
  cutParameter_interior (mul_nonneg hM (pow_nonneg hR.le 3)) (normalized_depth_open hR hz)

theorem depthJac_eq (M R z : ℝ) : depthJac M R z=R*localHeightDerivative (M*R^3) (rayAtDepth M R z) := by
  unfold depthJac heightJac localHeightDerivative; ring

theorem depthJac_pos {M R z : ℝ} (hM : 0≤M) (hR : 0<R) (hz : z∈Ioo (0:ℝ) (capDepth M R)) :
    0<depthJac M R z := by
  rw [depthJac_eq]; exact mul_pos hR (localHeight_pos (mul_nonneg hM (pow_nonneg hR.le 3))
    (Ioo_subset_Ioc_self (rayAtDepth_interior hM hR hz)))

theorem rayAtDepth_deriv {M R z : ℝ} (hM : 0≤M) (hR : 0<R) (hz : z∈Ioo (0:ℝ) (capDepth M R)) :
    HasDerivAt (rayAtDepth M R) (depthJac M R z)⁻¹ z := by
  have D := (cutParameter_d (mul_nonneg hM (pow_nonneg hR.le 3)) (normalized_depth_open hR hz)).comp z ((hasDerivAt_id' z).div_const R)
  exact D.congr_deriv (by rw [depthJac_eq]; simp [rayAtDepth,div_eq_mul_inv,mul_comm])

theorem rayAtDepth_height {M R z : ℝ} (hM : 0≤M) (hR : 0<R) (hz : z∈Ioc (0:ℝ) (capDepth M R)) :
    height R (physicalDisk (M*R^3)).1 (rayAtDepth M R z)=z := by
  obtain ⟨_,E⟩ := physicalCutParameter_spec (mul_nonneg hM (pow_nonneg hR.le 3)) (normalized_depth_mem hR hz)
  change R*exp _*_ = z
  rw [mul_assoc,rayAtDepth,show exp _*_=diskHeight (M*R^3) (physicalCutParameter (M*R^3) (z/R)) from rfl,E]
  field_simp

theorem rayAtDepth_radius (M R z : ℝ) :
    cylinderRadius R (physicalDisk (M*R^3)).1 (rayAtDepth M R z)=transverseExtent M R z := by
  simp only [rayAtDepth,transverseExtent,radiusAtDepth,cylinderRadius,one_mul]; ring

theorem depth_branch_exterior {M R z : ℝ} (hM : 0≤M) (hR : 0<R) (hz : z∈Ioc (0:ℝ) (capDepth M R)) :
    M*z^3<1 := by
  have e := (physical_disk_regular (mul_nonneg hM (pow_nonneg hR.le 3))).exterior _
    (physicalCutParameter_spec (mul_nonneg hM (pow_nonneg hR.le 3)) (normalized_depth_mem hR hz)).1
  rw [←rayAtDepth_height hM hR hz]; exact (coordinate_load M R _ _) ▸ e

theorem transverseExtent_pos {M R z : ℝ} (hM : 0≤M) (hR : 0<R) (hz : z∈Ioo (0:ℝ) (capDepth M R)) :
    0<transverseExtent M R z :=
  mul_pos hR (radiusAtDepth_positive (mul_nonneg hM (pow_nonneg hR.le 3)) (normalized_depth_open hR hz))

theorem physical_depth_momentum {M R z : ℝ} (hM : 0≤M) (hR : 0<R) (hz : z∈Ioo (0:ℝ) (capDepth M R)) :
    HasDerivAt (fun x=>depthMomentum M x (transverseExtent M R x) (transverseSlope M R x))
      (depthSource M z (transverseSlope M R z)) z := by
  let E := physical_disk_regular (mul_nonneg hM (pow_nonneg hR.le 3))
  have D := (pulled_depth_euler E hR (rayAtDepth_interior hM hR hz)).comp z (rayAtDepth_deriv hM hR hz)
  have G := rayAtDepth_height hM hR (Ioo_subset_Ioc_self hz)
  have K : depthJac M R z≠0 := (depthJac_pos hM hR hz).ne'
  apply (D.congr_of_eventuallyEq ?_).congr_deriv
  · change depthJac M R z * depthSource M _ (transverseSlope M R z) * _ = _
    rw [G]; field_simp
  · filter_upwards [Ioo_mem_nhds hz.1 hz.2] with y hy
    change _=depthMomentum M (height R _ (rayAtDepth M R y)) (cylinderRadius R _ (rayAtDepth M R y)) _
    rw [rayAtDepth_height hM hR (Ioo_subset_Ioc_self hy),rayAtDepth_radius]; rfl

theorem physical_depth_euler {M R z : ℝ} (hM : 0≤M) (hR : 0<R) (hz : z∈Ioo (0:ℝ) (capDepth M R)) :
    HasDerivAt (transverseSlope M R) (depthAccel M z (transverseExtent M R z) (transverseSlope M R z)) z := by
  have E := physical_disk_regular (mul_nonneg hM (pow_nonneg hR.le 3))
  have D := (cylindrical_slope_differentiable E (rayAtDepth_interior hM hR hz)).comp z (rayAtDepth_deriv hM hR hz).differentiableAt
  have J : DifferentiableAt ℝ (transverseSlope M R) z := D
  exact J.hasDerivAt.congr_deriv ((depth_euler_iff hz.1 (transverseExtent_pos hM hR hz)
    (depth_branch_exterior hM hR (Ioo_subset_Ioc_self hz)) (fixedDepth_dimension_derivative hM hR hz) J.hasDerivAt).mp
    (physical_depth_momentum hM hR hz))

#print axioms physical_depth_euler
end AdS4CFT3.DiskThermal.BlackBrane
