import AdS4CFT3.DiskBlackBraneDepthRadius
import AdS4CFT3.DiskBlackBraneExteriorFoliation

/-!
# Horizontal sections of the thermal RT wedge

At a *fixed physical depth*, not fixed polar angle, the meridional
section of the filled wedge is exactly the interval from zero to its
cylindrical radius. This identifies the whole transverse cross-section
and strictly orders the transverse radii for all concentric disks.
The cap depth and the cylindrical coordinate retain their boundary
length units throughout.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

def capDepth (M R : ℝ) := R*diskHeight (M*R^3) 1
def transverseExtent (M R z : ℝ) := R*radiusAtDepth (M*R^3) (z/R)

theorem normalized_depth_mem {M R z : ℝ} (hr : 0<R) (hz : z∈Ioc (0:ℝ) (capDepth M R)) :
    z/R∈Ioc (0:ℝ) (diskHeight (M*R^3) 1) :=
  ⟨div_pos hz.1 hr,(div_le_iff₀ hr).mpr (by simpa only [capDepth,mul_comm R] using hz.2)⟩

theorem rayLength_height (M R t : ℝ) : rayLength M R t*t=R*diskHeight (M*R^3) t := by
  unfold rayLength diskHeight; ring

theorem capDepth_eq_ray (M R : ℝ) : capDepth M R=rayLength M R 1 := by simp [capDepth,diskHeight,rayLength]

theorem capDepth_strict {M r R : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R) :
    capDepth M r<capDepth M R := by
  simpa only [capDepth_eq_ray] using rayLength_strictMono hM hr rR (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩)

theorem ray_at_fixed_depth {M R z : ℝ} (hM : 0≤M) (hr : 0<R) (hz : z∈Ioc (0:ℝ) (capDepth M R)) :
    let t := physicalCutParameter (M*R^3) (z/R)
    t∈Ioc (0:ℝ) 1 ∧ rayPoint t (rayLength M R t)=(transverseExtent M R z,z) := by
  let m := M*R^3
  have hm : 0≤m := mul_nonneg hM (pow_nonneg hr.le 3)
  obtain ⟨I,H⟩ := physicalCutParameter_spec hm (normalized_depth_mem hr hz)
  refine ⟨I,Prod.ext ?_ ?_⟩
  · unfold rayPoint rayLength transverseExtent radiusAtDepth cylinderRadius
    simp only [one_mul,ang]; ring
  · change rayLength M R _*_=z
    rw [rayLength_height,H]; field_simp

theorem transverseExtent_surface {M R z : ℝ} (hM : 0≤M) (hr : 0<R) (hz : z∈Ioc (0:ℝ) (capDepth M R)) :
    (transverseExtent M R z,z)∈thermalSurface M R :=
  ⟨_,Ioc_subset_Icc_self (ray_at_fixed_depth hM hr hz).1,(ray_at_fixed_depth hM hr hz).2⟩

theorem transverseExtent_nonnegative {M R z : ℝ} (hM : 0≤M) (hr : 0<R) (hz : z∈Ioc (0:ℝ) (capDepth M R)) :
    0≤transverseExtent M R z := by
  have Q := (ray_at_fixed_depth hM hr hz).2
  have P := congrArg Prod.fst Q
  simp only [Prod.fst] at P; rw [←P]; exact mul_nonneg (rayLength_pos hr _).le (sqrt_nonneg _)

theorem wedge_horizontal_le {M R z ρ : ℝ} (hM : 0≤M) (hr : 0<R) (hz : z∈Ioc (0:ℝ) (capDepth M R))
    (W : (ρ,z)∈thermalWedge M R) : ρ≤transverseExtent M R z := by
  let m := M*R^3
  let b := physicalCutParameter m (z/R)
  have hm : 0≤m := mul_nonneg hM (pow_nonneg hr.le 3)
  obtain ⟨Ib,Hb⟩ := physicalCutParameter_spec hm (normalized_depth_mem hr hz)
  obtain ⟨t,It,v,Iv,Q⟩ := W
  have zv : v*t=z := congrArg Prod.snd Q
  have low : b≤t := by
    apply ((diskHeight_mono hm).le_iff_le (Ioc_subset_Icc_self Ib) It).mp
    rw [Hb]; apply (div_le_iff₀ hr).mpr
    rw [mul_comm _ R,←rayLength_height,←zv]; exact mul_le_mul_of_nonneg_right Iv.2 It.1
  have ct := (ray_at_fixed_depth hM hr hz).2
  change rayPoint b (rayLength M R b)=(transverseExtent M R z,z) at ct
  have zb : rayLength M R b*b=z := congrArg Prod.snd ct
  have vv : v≤rayLength M R b := by
    apply (mul_le_mul_iff_left₀ Ib.1).mp
    calc v*b ≤ v*t := mul_le_mul_of_nonneg_left low Iv.1
         _ = _ := zv.trans zb.symm
  have O := rayPoint_norm It v
  have B := rayPoint_norm (Ioc_subset_Icc_self Ib) (rayLength M R b)
  rw [Q] at O; rw [ct] at B
  have rp : 0≤ρ := by
    rw [←show (rayPoint t v).1=ρ from congrArg Prod.fst Q]; exact mul_nonneg Iv.1 (sqrt_nonneg _)
  have ep := transverseExtent_nonnegative hM hr hz
  have E := pow_le_pow_left₀ Iv.1 vv 2
  change ρ^2+z^2=v^2 at O; change (transverseExtent M R z)^2+z^2=(rayLength M R b)^2 at B
  exact (sq_le_sq₀ rp ep).mp (by linarith only [O,B,E])

theorem horizontal_wedge_iff {M R z ρ : ℝ} (hM : 0≤M) (hr : 0<R) (hz : z∈Ioc (0:ℝ) (capDepth M R)) :
    (ρ,z)∈thermalWedge M R ↔ ρ∈Icc (0:ℝ) (transverseExtent M R z) := by
  constructor
  · intro w
    obtain ⟨t,ht,v,hv,E⟩ := w
    exact ⟨by rw [←show (rayPoint t v).1=ρ from congrArg Prod.fst E]; exact mul_nonneg hv.1 (sqrt_nonneg _),
      wedge_horizontal_le hM hr hz ⟨t,ht,v,hv,E⟩⟩
  · intro bounds
    let m := M*R^3
    let b := physicalCutParameter m (z/R)
    have hm : 0≤m := mul_nonneg hM (pow_nonneg hr.le 3)
    obtain ⟨t,ht,v,hv,E⟩ := quadrant_polar bounds.1 hz.1.le
    have Q := (ray_at_fixed_depth hM hr hz).2
    change rayPoint b (rayLength M R b)=(transverseExtent M R z,z) at Q
    obtain ⟨Ib,Hb⟩ := physicalCutParameter_spec hm (normalized_depth_mem hr hz)
    have O := rayPoint_norm ht v
    have B := rayPoint_norm (Ioc_subset_Icc_self Ib) (rayLength M R b)
    rw [E] at O; rw [Q] at B
    change ρ^2+z^2=v^2 at O; change (transverseExtent M R z)^2+z^2=(rayLength M R b)^2 at B
    have vv := (sq_le_sq₀ hv (rayLength_pos hr b).le).mp
      (show v^2≤(rayLength M R b)^2 by linarith only [O,B,pow_le_pow_left₀ bounds.1 bounds.2 2])
    have zb : rayLength M R b*b=z := congrArg Prod.snd Q
    have zv : v*t=z := congrArg Prod.snd E
    have vp : 0<v := lt_of_le_of_ne hv (by intro h; subst v; simp only [zero_mul] at zv; exact hz.1.ne zv)
    have tp : 0<t := lt_of_le_of_ne ht.1 (by intro h; subst t; simp only [mul_zero] at zv; exact hz.1.ne zv)
    have bt : b≤t := by
      apply (mul_le_mul_iff_right₀ vp).mp
      exact (mul_le_mul_of_nonneg_right vv Ib.1.le).trans_eq (zb.trans zv.symm)
    have H := (diskHeight_mono hm).monotoneOn (Ioc_subset_Icc_self Ib) ht bt
    rw [Hb] at H
    have H' := (div_le_iff₀ hr).mp H
    rw [mul_comm _ R,←rayLength_height,←zv] at H'
    exact ⟨t,ht,v,⟨hv,(mul_le_mul_iff_left₀ tp).mp H'⟩,E⟩

theorem transverse_extent_order {M r R z : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R)
    (hz : z∈Ioc (0:ℝ) (capDepth M r)) : transverseExtent M r z<transverseExtent M R z := by
  have hz' : z∈Ioc (0:ℝ) (capDepth M R) := ⟨hz.1,hz.2.trans (capDepth_strict hM hr rR).le⟩
  have S := transverseExtent_surface hM hr hz
  have W := thermal_wedge_subset hM hr rR (surface_inside_wedge hr S)
  apply lt_of_le_of_ne (wedge_horizontal_le hM (hr.trans rR) hz' W)
  intro e
  have N := Set.disjoint_left.mp (thermal_surfaces_disjoint hM hr rR) S
  rw [e] at N
  exact N (transverseExtent_surface hM (hr.trans rR) hz')

#print axioms horizontal_wedge_iff
#print axioms transverse_extent_order
end AdS4CFT3.DiskThermal.BlackBrane
