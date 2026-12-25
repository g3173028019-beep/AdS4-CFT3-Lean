import AdS4CFT3.DiskBlackBraneRimMergerExponent

/-!
# The physical RT cap in shared holographic depth

The square of the disk's horizontal radius has a simple zero with exact
coefficient 2z*/(1−Mz*³). This transfers the rotational cap bowing from
the polar chart to proper boundary-coordinate depth and does not
differentiate the singular transverse slope at the axis.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

def capOpening (M R : ℝ) := 2*capDepth M R/(1-M*(capDepth M R)^3)

theorem capOpening_pos {M R : ℝ} (hM : 0≤M) (hr : 0<R) : 0<capOpening M R := by
  have P := capDepth_positive (M:=M) hr
  exact div_pos (by positivity) (sub_pos.mpr (depth_branch_exterior hM hr ⟨P,le_rfl⟩))

theorem rayAtDepth_tip_filter {M R : ℝ} (hM : 0≤M) (hr : 0<R) :
    Tendsto (rayAtDepth M R) (𝓝[<] (capDepth M R)) (𝓝[<] (1:ℝ)) := by
  apply (cutParameter_at_tip (mul_nonneg hM (pow_nonneg hr.le 3))).comp
  apply tendsto_nhdsWithin_iff.mpr; constructor
  · have T := (continuousAt_id.div_const R).tendsto (x:=capDepth M R)
    have q : capDepth M R/R=diskHeight (M*R^3) 1 := by unfold capDepth; field_simp [hr.ne']
    rw [←q]; exact T.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact (div_lt_iff₀ hr).mpr ((show z<capDepth M R from hz).trans_eq (mul_comm R _))

theorem transverse_cap_bowing {M R : ℝ} (hM : 0≤M) (hr : 0<R) :
    Tendsto (fun z=>(capDepth M R-z)/(transverseExtent M R z)^2) (𝓝[<] (capDepth M R)) (𝓝 ((capOpening M R)⁻¹)) := by
  let u := (physicalDisk (M*R^3)).1
  have H := (cap_bowing (physical_disk_regular (mul_nonneg hM (pow_nonneg hr.le 3))) hr).comp (rayAtDepth_tip_filter hM hr)
  have e : height R u 1=capDepth M R := by simp [height,capDepth,diskHeight,u]
  change Tendsto _ _ (𝓝 ((1-M*(height R u 1)^3)/(2*height R u 1))) at H
  rw [e,show (1-M*(capDepth M R)^3)/(2*capDepth M R)=(capOpening M R)⁻¹ by simp [capOpening]] at H
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsLT (capDepth_positive (M:=M) hr)] with z I
  let t := rayAtDepth M R z
  have TI := rayAtDepth_interior hM hr I
  have ys : axisRadiusSq R u t=(cylinderRadius R u t)^2 := by
    have v : 0≤ang t := (ang_pos TI).le
    simp only [axisRadiusSq,cylinderRadius,mul_pow,sq_sqrt v]
  change (capDepth M R-height R u t)/axisRadiusSq R u t=(capDepth M R-z)/(transverseExtent M R z)^2
  rw [ys]
  change (capDepth M R-height R (physicalDisk (M*R^3)).1 (rayAtDepth M R z))/(cylinderRadius R (physicalDisk (M*R^3)).1 (rayAtDepth M R z))^2=_
  rw [rayAtDepth_height hM hr (Ioo_subset_Ioc_self I),rayAtDepth_radius]

theorem transverse_cap_opening {M R : ℝ} (hM : 0≤M) (hr : 0<R) :
    Tendsto (fun z=>(transverseExtent M R z)^2/(capDepth M R-z)) (𝓝[<] (capDepth M R)) (𝓝 (capOpening M R)) := by
  have H := (transverse_cap_bowing hM hr).inv₀ (inv_ne_zero (capOpening_pos hM hr).ne')
  simpa only [inv_inv,inv_div] using H

theorem transverse_cap_square_root {M R : ℝ} (hM : 0≤M) (hr : 0<R) :
    Tendsto (fun z=>transverseExtent M R z/sqrt (capDepth M R-z)) (𝓝[<] (capDepth M R)) (𝓝 (sqrt (capOpening M R))) := by
  apply (transverse_cap_opening hM hr).sqrt.congr'
  filter_upwards [Ioo_mem_nhdsLT (capDepth_positive (M:=M) hr)] with z I
  change sqrt ((transverseExtent M R z)^2/(capDepth M R-z))=_
  rw [sqrt_div (sq_nonneg _),sqrt_sq (transverseExtent_pos hM hr I).le]

#print axioms transverse_cap_opening
end AdS4CFT3.DiskThermal.BlackBrane
