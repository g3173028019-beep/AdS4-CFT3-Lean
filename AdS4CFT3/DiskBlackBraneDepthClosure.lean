import AdS4CFT3.DiskBlackBraneTerminalTilt

/-!
# Both endpoints of the physical cylindrical disk

The inverse cutoff is defined by exact attainment, including at zero.
One-sided continuity of the inverse at both endpoints glues the whole
fixed-depth section into a compact interval of nonnegative radii. This
provides the boundary data for comparison of disks whose rims touch.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

theorem cutParameter_zero {m : ℝ} (hm : 0≤m) : physicalCutParameter m 0=0 := by
  classical
  have I : (0:ℝ)∈Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have h : ∃e∈Icc (0:ℝ) 1,diskHeight m e=0 := ⟨0,I,diskHeight_zero m⟩
  rw [physicalCutParameter,dif_pos h]
  exact (diskHeight_mono hm).injOn h.choose_spec.1 I (h.choose_spec.2.trans (diskHeight_zero m).symm)

theorem radiusAtDepth_zero {m : ℝ} (hm : 0≤m) : radiusAtDepth m 0=1 := by
  simp [radiusAtDepth,cutParameter_zero hm,cylinderRadius,(physical_disk_regular hm).anchored,ang]

theorem transverseExtent_zero {M R : ℝ} (hM : 0≤M) (hr : 0<R) : transverseExtent M R 0=R := by
  simp [transverseExtent,radiusAtDepth_zero (mul_nonneg hM (pow_nonneg hr.le 3))]

theorem cutParameter_maps_closed {m : ℝ} (hm : 0≤m) :
    MapsTo (physicalCutParameter m) (Icc 0 (diskHeight m 1)) (Icc 0 1) := by
  intro z hz
  rcases eq_or_lt_of_le hz.1 with e|p
  · subst z; rw [cutParameter_zero hm]; exact ⟨le_rfl,zero_le_one⟩
  · exact Ioc_subset_Icc_self (physicalCutParameter_spec hm ⟨p,hz.2⟩).1

theorem cutParameter_closed_cont {m : ℝ} (hm : 0≤m) :
    ContinuousOn (physicalCutParameter m) (Icc 0 (diskHeight m 1)) := by
  intro z hz
  rcases eq_or_lt_of_le hz.1 with e|p
  · subst z
    have J : ContinuousWithinAt (physicalCutParameter m) (Ioi 0) 0 := by
      unfold ContinuousWithinAt; rw [cutParameter_zero hm]; exact (tendsto_nhdsWithin_iff.mp (physicalCutParameter_limit hm)).1
    exact (continuousWithinAt_Ioi_iff_Ici.mp J).mono fun _ h=>h.1
  rcases eq_or_lt_of_le hz.2 with e|l
  · subst z
    have J : ContinuousWithinAt (physicalCutParameter m) (Iio (diskHeight m 1)) (diskHeight m 1) := by
      unfold ContinuousWithinAt; rw [cutParameter_inverse hm ⟨zero_lt_one,le_rfl⟩]
      exact (tendsto_nhdsWithin_iff.mp (cutParameter_at_tip hm)).1
    exact (continuousWithinAt_Iio_iff_Iic.mp J).mono fun _ h=>h.2
  exact (cutParameter_contAt hm ⟨p,l⟩).continuousWithinAt

theorem radiusAtDepth_closed_cont {m : ℝ} (hm : 0≤m) :
    ContinuousOn (radiusAtDepth m) (Icc 0 (diskHeight m 1)) :=
  (cylinderRadius_cont (R:=1) (physical_disk_regular hm)).comp (cutParameter_closed_cont hm) (cutParameter_maps_closed hm)

theorem transverseExtent_closed_cont {M R : ℝ} (hM : 0≤M) (hr : 0<R) :
    ContinuousOn (transverseExtent M R) (Icc 0 (capDepth M R)) := by
  have I : MapsTo (fun z : ℝ=>z/R) (Icc 0 (capDepth M R)) (Icc 0 (diskHeight (M*R^3) 1)) :=
    fun z hz=>⟨div_nonneg hz.1 hr.le,(div_le_iff₀ hr).mpr (hz.2.trans_eq (mul_comm R _))⟩
  exact continuousOn_const.mul ((radiusAtDepth_closed_cont (mul_nonneg hM (pow_nonneg hr.le 3))).comp
    (continuous_id.div_const R).continuousOn I)

theorem transverseExtent_tip {M R : ℝ} (hM : 0≤M) (hr : 0<R) :
    transverseExtent M R (capDepth M R)=0 := by
  unfold transverseExtent capDepth; rw [mul_div_cancel_left₀ _ hr.ne',radiusAtDepth_tip (mul_nonneg hM (pow_nonneg hr.le 3)),mul_zero]

#print axioms transverseExtent_closed_cont
end AdS4CFT3.DiskThermal.BlackBrane
