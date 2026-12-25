import AdS4CFT3.DiskBlackBraneHorizontalSections

/-!
# Vertical meridian tangent at the physical turning depth

The polar slope is regular at the axis but dρ/dz diverges there.
The inverse-height limit and exact cylindrical slope identify the
divergence to negative infinity, giving a terminal comparison
condition for two disks with distinct turning depths. The larger
disk's slope stays finite at the smaller tip.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

theorem cutParameter_at_tip {m : ℝ} (hm : 0≤m) :
    Tendsto (physicalCutParameter m) (𝓝[<] (diskHeight m 1)) (𝓝[<] (1:ℝ)) := by
  have hp : 0<diskHeight m 1 := mul_pos (exp_pos _) zero_lt_one
  have E : Ioo (0:ℝ) (diskHeight m 1)∈𝓝[<] (diskHeight m 1) := Ioo_mem_nhdsLT hp
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨?_,?_⟩,?_⟩
  · intro a a1
    rcases lt_or_ge 0 a with ap|an
    · have I : a∈Ioo (0:ℝ) 1 := ⟨ap,a1⟩
      have d := diskHeight_mono hm (Ioo_subset_Icc_self I) (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩) a1
      filter_upwards [E,Ioo_mem_nhdsLT d] with ζ h low
      have J := cutParameter_strictMono hm (diskHeight_mem hm (Ioo_subset_Ioc_self I)) (Ioo_subset_Ioc_self h) low.1
      rwa [cutParameter_inverse hm (Ioo_subset_Ioc_self I)] at J
    · filter_upwards [E] with ζ h; exact an.trans_lt (cutParameter_interior hm h).1
  · intro b h
    filter_upwards [E] with ζ q; exact (cutParameter_interior hm q).2.trans h
  · filter_upwards [E] with ζ q; exact (cutParameter_interior hm q).2

theorem cylinderSlope_at_axis {m : ℝ} {u p : ℝ→ℝ} (S : Extremal m u p) :
    Tendsto (fun t=>cylinderSlope t (p t)) (𝓝[<] (1:ℝ)) atBot := by
  let l := 𝓝[<] (1:ℝ)
  have T : Tendsto (fun t:ℝ=>t) l (𝓝 1) := nhdsWithin_le_nhds
  have I : Ioo (0:ℝ) 1∈l := Ioo_mem_nhdsLT zero_lt_one
  have C := S.regular 1 (show (1:ℝ)∈Ioc 0 1 from ⟨zero_lt_one,le_rfl⟩)
  have P : Tendsto p l (𝓝 (p 1)) := (C.mono_of_mem_nhdsWithin (mem_of_superset I Ioo_subset_Ioc_self)).tendsto
  have A : Tendsto ang l (𝓝 0) := by
    unfold ang
    simpa only [one_pow,sub_self] using (tendsto_const_nhds (x:=(1:ℝ))).sub (T.pow 2)
  have J : Tendsto (fun t=>ang t*p t-t) l (𝓝 (-1)) := by
    simpa only [zero_mul,zero_sub] using (A.mul P).sub T
  have B : Tendsto (fun t=>sqrt (ang t)*(1+t*p t)) l (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr; constructor
    · simpa only [sqrt_zero,zero_mul] using A.sqrt.mul ((T.mul P).const_add 1)
    · filter_upwards [I] with t ht; exact mul_pos (sqrt_pos.mpr (ang_pos ht)) (incline_pos S (Ioo_subset_Ioc_self ht))
  have R := (tendsto_inv_nhdsGT_zero.comp B).atTop_mul_neg (by norm_num : (-1:ℝ)<0) J
  apply R.congr; intro t; unfold cylinderSlope; change _⁻¹*_=_
  rw [div_eq_mul_inv,mul_comm]

theorem slopeAtDepth_tip_limit {m : ℝ} (hm : 0≤m) :
    Tendsto (slopeAtDepth m) (𝓝[<] (diskHeight m 1)) atBot :=
  (cylinderSlope_at_axis (physical_disk_regular hm)).comp (cutParameter_at_tip hm)

theorem slopeAtDepth_contAt {m ζ : ℝ} (hm : 0≤m) (hζ : ζ∈Ioo (0:ℝ) (diskHeight m 1)) :
    ContinuousAt (slopeAtDepth m) ζ := by
  let t := physicalCutParameter m ζ
  have I := cutParameter_interior hm hζ
  have N := Ioo_mem_nhds I.1 I.2
  have C : ContinuousAt (physicalDisk m).2 t := ((physical_disk_regular hm).regular.mono Ioo_subset_Ioc_self).continuousAt N
  have co := cutParameter_contAt hm hζ
  have U := C.comp co
  have A : ContinuousAt (fun y=>ang (physicalCutParameter m y)) ζ := path_ang_cont.continuousAt.comp co
  have P := (A.mul U).sub co
  apply P.div (A.sqrt.mul (continuousAt_const.add (co.mul U)))
  exact (mul_pos (sqrt_pos.mpr (ang_pos I)) (incline_pos (physical_disk_regular hm) (Ioo_subset_Ioc_self I))).ne'

#print axioms slopeAtDepth_tip_limit
#print axioms slopeAtDepth_contAt
end AdS4CFT3.DiskThermal.BlackBrane
