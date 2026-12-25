import AdS4CFT3.DiskBlackBraneCylinderEuler
import AdS4CFT3.DiskBlackBraneCutAttainment
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Actual differentiable fixed-depth radius of the global thermal disk

The proper-depth cutoff parameter is not a formal inverse: below the
turning point it is differentiable and its derivative is the reciprocal
of the positive height Jacobian. Composing gives the true cylindrical
radius and strict decrease down the black-brane exterior. This makes
fixed-depth comparisons of disks a well-posed operation.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

theorem diskHeight_mem {m t : ℝ} (hm : 0≤m) (ht : t∈Ioc (0:ℝ) 1) :
    diskHeight m t∈Ioc (0:ℝ) (diskHeight m 1) := by
  exact ⟨mul_pos (exp_pos _) ht.1,(diskHeight_mono hm).monotoneOn (Ioc_subset_Icc_self ht) ⟨zero_le_one,le_rfl⟩ ht.2⟩

theorem cutParameter_inverse {m t : ℝ} (hm : 0≤m) (ht : t∈Ioc (0:ℝ) 1) :
    physicalCutParameter m (diskHeight m t)=t := by
  obtain ⟨E,S⟩ := physicalCutParameter_spec hm (diskHeight_mem hm ht)
  exact (diskHeight_mono hm).injOn (Ioc_subset_Icc_self E) (Ioc_subset_Icc_self ht) S

theorem cutParameter_interior {m ζ : ℝ} (hm : 0≤m) (hζ : ζ∈Ioo (0:ℝ) (diskHeight m 1)) :
    physicalCutParameter m ζ∈Ioo (0:ℝ) 1 := by
  obtain ⟨I,S⟩ := physicalCutParameter_spec hm (Ioo_subset_Ioc_self hζ)
  exact ⟨I.1,((diskHeight_mono hm).lt_iff_lt (Ioc_subset_Icc_self I) ⟨zero_le_one,le_rfl⟩).mp (S.trans_lt hζ.2)⟩

theorem cutParameter_strictMono {m : ℝ} (hm : 0≤m) :
    StrictMonoOn (physicalCutParameter m) (Ioc (0:ℝ) (diskHeight m 1)) := by
  intro x hx y hy l
  obtain ⟨X,E⟩ := physicalCutParameter_spec hm hx
  obtain ⟨Y,G⟩ := physicalCutParameter_spec hm hy
  exact ((diskHeight_mono hm).lt_iff_lt (Ioc_subset_Icc_self X) (Ioc_subset_Icc_self Y)).mp
    (E.trans_lt (l.trans_eq G.symm))

theorem cutParameter_contAt {m ζ : ℝ} (hm : 0≤m) (hζ : ζ∈Ioo (0:ℝ) (diskHeight m 1)) :
    ContinuousAt (physicalCutParameter m) ζ := by
  have I := cutParameter_interior hm hζ
  apply (cutParameter_strictMono hm).continuousAt_of_image_mem_nhds (Ioc_mem_nhds hζ.1 hζ.2)
  apply mem_of_superset (Ioo_mem_nhds I.1 I.2)
  intro x hx
  exact ⟨diskHeight m x,diskHeight_mem hm (Ioo_subset_Ioc_self hx),cutParameter_inverse hm (Ioo_subset_Ioc_self hx)⟩

def localHeightDerivative (m t : ℝ) := exp ((physicalDisk m).1 t)*(1+t*(physicalDisk m).2 t)

theorem localHeight_pos {m t : ℝ} (hm : 0≤m) (ht : t∈Ioc (0:ℝ) 1) : 0<localHeightDerivative m t :=
  mul_pos (exp_pos _) (incline_pos (physical_disk_regular hm) ht)

theorem diskHeight_d {m t : ℝ} (hm : 0≤m) (ht : t∈Ioo (0:ℝ) 1) :
    HasDerivAt (diskHeight m) (localHeightDerivative m t) t := by
  apply (((physical_disk_regular hm).tangent t ht).exp.fun_mul (hasDerivAt_id' t)).congr_deriv
  unfold localHeightDerivative; ring

theorem cutParameter_d {m ζ : ℝ} (hm : 0≤m) (hζ : ζ∈Ioo (0:ℝ) (diskHeight m 1)) :
    HasDerivAt (physicalCutParameter m) (localHeightDerivative m (physicalCutParameter m ζ))⁻¹ ζ := by
  have I := cutParameter_interior hm hζ
  apply HasDerivAt.of_local_left_inverse (cutParameter_contAt hm hζ) (diskHeight_d hm I)
    (localHeight_pos hm (Ioo_subset_Ioc_self I)).ne'
  filter_upwards [Ioo_mem_nhds hζ.1 hζ.2] with y hy
  exact (physicalCutParameter_spec hm (Ioo_subset_Ioc_self hy)).2

def radiusAtDepth (m ζ : ℝ) := cylinderRadius 1 (physicalDisk m).1 (physicalCutParameter m ζ)
def slopeAtDepth (m ζ : ℝ) := cylinderSlope (physicalCutParameter m ζ) ((physicalDisk m).2 (physicalCutParameter m ζ))

theorem radiusAtDepth_d {m ζ : ℝ} (hm : 0≤m) (hζ : ζ∈Ioo (0:ℝ) (diskHeight m 1)) :
    HasDerivAt (radiusAtDepth m) (slopeAtDepth m ζ) ζ := by
  have I := cutParameter_interior hm hζ
  have D := (cylinder_radius_derivative (R:=1) (physical_disk_regular hm) I).comp ζ (cutParameter_d hm hζ)
  apply D.congr_deriv
  unfold localHeightDerivative slopeAtDepth cylinderSlope
  field_simp [(exp_pos _).ne',(sqrt_pos.mpr (ang_pos I)).ne',
    (incline_pos (physical_disk_regular hm) (Ioo_subset_Ioc_self I)).ne'] <;> ring

theorem radiusAtDepth_antitone {m : ℝ} (hm : 0≤m) :
    StrictAntiOn (radiusAtDepth m) (Ioc (0:ℝ) (diskHeight m 1)) := by
  intro a ha b hb lt
  exact cylinder_radius_antitone (physical_disk_regular hm) hm zero_lt_one
    (Ioc_subset_Icc_self (physicalCutParameter_spec hm ha).1)
    (Ioc_subset_Icc_self (physicalCutParameter_spec hm hb).1) (cutParameter_strictMono hm ha hb lt)

theorem radiusAtDepth_tip {m : ℝ} (hm : 0≤m) : radiusAtDepth m (diskHeight m 1)=0 := by
  rw [radiusAtDepth,cutParameter_inverse hm ⟨zero_lt_one,le_rfl⟩]
  simp [cylinderRadius,ang]

theorem radiusAtDepth_positive {m ζ : ℝ} (hm : 0≤m) (hζ : ζ∈Ioo (0:ℝ) (diskHeight m 1)) :
    0<radiusAtDepth m ζ := by
  have hp : 0<diskHeight m 1 := mul_pos (exp_pos _) zero_lt_one
  have J := radiusAtDepth_antitone hm (Ioo_subset_Ioc_self hζ) (show diskHeight m 1∈Ioc (0:ℝ) (diskHeight m 1) from ⟨hp,le_rfl⟩) hζ.2
  rwa [radiusAtDepth_tip hm] at J

#print axioms radiusAtDepth_d
#print axioms radiusAtDepth_antitone
end AdS4CFT3.DiskThermal.BlackBrane
