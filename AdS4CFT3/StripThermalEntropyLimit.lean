import AdS4CFT3.StripThermalWide
/-! # Extensive thermal entropy from the actual RT integral
At fixed horizon z_h=1, as Z→1⁻ the strip width diverges and its
finite transverse-area density divided by width tends to one, the
horizon area per unit planar area. The Bekenstein–Hawking normalization
L²/(4G) is then restored. -/
noncomputable section
namespace AdS4CFT3.StripThermal
open Real Set MeasureTheory Filter
open scoped Topology

theorem offset_ratio_zero :
    Tendsto (fun Z=>2/Z*(offset Z-1)/width Z) (𝓝[<]1) (𝓝 0):=by
  have h := (tendsto_inv_atTop_zero.comp width_diverges).const_mul (8:ℝ)
  rw [mul_zero] at h
  apply squeeze_zero_norm' _ h
  have w:=width_diverges.eventually (eventually_ge_atTop (1:ℝ))
  filter_upwards [w,self_mem_nhdsWithin,(eventually_gt_nhds (by norm_num : (1/2:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with Z hw h1 h0
  have hz:0<Z:=by linarith
  have hp:0<width Z:=by linarith
  have ho:=cal_offset_bound (show Z∈Ioo (0:ℝ) 1 from ⟨hz,h1⟩)
  have ab:|offset Z-1|≤2:=abs_le.mpr (by constructor <;> linarith [ho.1,ho.2])
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (show 0≤2/Z by positivity),
    abs_of_pos hp]
  change 2/Z*|offset Z-1|/width Z≤8*(width Z)⁻¹
  rw [←div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ hp.le
  have a:(2:ℝ)/Z≤4:=(div_le_iff₀ hz).2 (by linarith)
  nlinarith [mul_le_mul a ab (abs_nonneg _) (by norm_num : (0:ℝ)≤4)]

theorem area_per_width_horizon :
    Tendsto (fun Z=>area Z/width Z) (𝓝[<]1) (𝓝 1):=by
  have C:ContinuousAt (fun Z:ℝ=>1/Z^2) 1:=by fun_prop (disch:=norm_num)
  have L:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1))
  have L':Tendsto (fun Z:ℝ=>1/Z^2) (𝓝[<]1) (𝓝 1):=by simpa using L
  have H:=L'.add offset_ratio_zero
  rw [add_zero] at H
  apply H.congr'
  have w:=width_diverges.eventually (eventually_ge_atTop (1:ℝ))
  filter_upwards [w,self_mem_nhdsWithin,(eventually_gt_nhds (by norm_num : (1/2:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with Z hw h1 h0
  have hz:0<Z:=by linarith
  have wp:0<width Z:=by linarith
  change 1/Z^2+2/Z*(offset Z-1)/width Z=area Z/width Z
  rw [area_width_identity ⟨hz,h1⟩]
  field_simp [hz.ne',wp.ne'] <;>ring

theorem horizon_entropy_density (L G:ℝ):
    Tendsto (fun Z=>L^2/(4*G)*(area Z/width Z)) (𝓝[<]1) (𝓝 (L^2/(4*G))):=by
  simpa using area_per_width_horizon.const_mul (L^2/(4*G))

#print axioms offset_ratio_zero
#print axioms area_per_width_horizon
#print axioms horizon_entropy_density
end AdS4CFT3.StripThermal
