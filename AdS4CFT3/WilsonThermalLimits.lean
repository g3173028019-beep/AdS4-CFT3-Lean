import AdS4CFT3.WilsonThermalPotential
/-! Exact short-distance vacuum Coulomb coefficient and vanishing
connected potential relative to two straight strings at the horizon. -/
noncomputable section
namespace AdS4CFT3.WilsonThermal
open Real Set Filter MeasureTheory
open scoped Topology

theorem near_zero:∀ᶠ Z:ℝ in 𝓝[>]0,Z∈Ioo 0 1:=by
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num:(0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with Z z0 z1
  exact ⟨z0,z1⟩
theorem near_one:∀ᶠ Z:ℝ in 𝓝[<]1,Z∈Ioo 0 1:=by
  filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds (by norm_num:(0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with Z z1 z0
  exact ⟨z0,z1⟩

theorem near_zero_le:𝓝[>] (0:ℝ)≤𝓝[Icc 0 1]0:=
  nhdsWithin_le_iff.mpr (near_zero.mono fun _ h=>Ioo_subset_Icc_self h)
theorem near_one_le:𝓝[<] (1:ℝ)≤𝓝[Icc 0 1]1:=
  nhdsWithin_le_iff.mpr (near_one.mono fun _ h=>Ioo_subset_Icc_self h)

theorem offset_uv:Tendsto offset (𝓝[>]0) (𝓝 (1-2*StripRT.widthConstant)):=by
  have H:ContinuousWithinAt offset (Icc 0 1) 0:=offset_continuous 0 (by norm_num)
  have L:=H.tendsto.mono_left near_zero_le
  rw [offset_zero] at L;exact L
theorem offset_ir:Tendsto offset (𝓝[<]1) (𝓝 0):=by
  have H:ContinuousWithinAt offset (Icc 0 1) 1:=offset_continuous 1 (by norm_num)
  have L:=H.tendsto.mono_left near_one_le
  rw [offset_one] at L;exact L
theorem slope_uv:Tendsto slopeIntegral (𝓝[>]0) (𝓝 StripRT.widthConstant):=by
  have H:ContinuousWithinAt slopeIntegral (Icc 0 1) 0:=slopeInt_continuous 0 (by norm_num)
  have L:=H.tendsto.mono_left near_zero_le
  rw [integral_zero_eq] at L;exact L
theorem slope_ir:Tendsto slopeIntegral (𝓝[<]1) (𝓝 0):=by
  have H:ContinuousWithinAt slopeIntegral (Icc 0 1) 1:=slopeInt_continuous 1 (by norm_num)
  have L:=H.tendsto.mono_left near_one_le
  rw [integral_one_eq] at L;exact L
theorem black_uv:Tendsto (fun Z:ℝ=>sqrt (black Z)) (𝓝[>]0) (𝓝 1):=by
  have H:ContinuousAt (fun Z:ℝ=>sqrt (black Z)) 0:=by unfold black StripThermal.black;fun_prop
  have L:=H.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  simpa [black,StripThermal.black] using L
theorem black_ir:Tendsto (fun Z:ℝ=>sqrt (black Z)) (𝓝[<]1) (𝓝 0):=by
  have H:ContinuousAt (fun Z:ℝ=>sqrt (black Z)) 1:=by unfold black StripThermal.black;fun_prop
  have L:=H.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1))
  simpa [black,StripThermal.black] using L

theorem connected_uv :
    Tendsto (fun Z=>width Z*potential Z) (𝓝[>]0) (𝓝 (-4*StripRT.widthConstant^2)):=by
  have L:=(slope_uv.const_mul (4:ℝ)).mul ((offset_uv.add (black_uv.mul slope_uv)).sub_const 1)
  have eq:4*StripRT.widthConstant*(1-2*StripRT.widthConstant+1*StripRT.widthConstant-1)= -4*StripRT.widthConstant^2:=by ring
  rw [eq] at L
  apply L.congr'
  filter_upwards [near_zero] with Z hz
  change 4*slopeIntegral Z*(offset Z+sqrt (black Z)*slopeIntegral Z-1)=width Z*potential Z
  rw [potential_identity hz]
  unfold width slopeIntegral
  field_simp [hz.1.ne'];ring

theorem connected_ir :
    Tendsto screenedPotential (𝓝[<]1) (𝓝 0):=by
  have C:ContinuousAt (fun Z:ℝ=>2/Z) 1:=by fun_prop (disch:=norm_num)
  have D:Tendsto (fun Z:ℝ=>2/Z) (𝓝[<]1) (𝓝 2):=by
    simpa using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1))
  have H:=(D.mul ((offset_ir.add (black_ir.mul slope_ir)).sub_const 1)).add_const 2
  norm_num at H
  apply H.congr'
  filter_upwards [near_one] with Z hz
  unfold screenedPotential
  rw [potential_identity hz]

theorem short_potential_negative:
    ∀ᶠ Z:ℝ in 𝓝[>]0,screenedPotential Z<0:=by
  have c:=StripRT.widthConstant_pos
  have X:Tendsto width (𝓝[>]0) (𝓝 0):=by
    have h:=width_continuous 0 (by norm_num : (0:ℝ)∈Icc 0 1)
    have h2:=h.tendsto.mono_left near_zero_le
    rwa [width_endpoints.1] at h2
  have L:=connected_uv.add (X.const_mul (2:ℝ))
  rw [mul_zero,add_zero] at L
  have E:=L.eventually (eventually_lt_nhds (show -4*StripRT.widthConstant^2<0 by nlinarith))
  filter_upwards [E,near_zero] with Z z hz
  have wp:=width_positive hz
  unfold screenedPotential
  by_contra! h
  have n:=mul_nonneg wp.le h
  change width Z*potential Z+2*width Z<0 at z
  nlinarith

#print axioms connected_uv
#print axioms connected_ir
#print axioms short_potential_negative
end AdS4CFT3.WilsonThermal
