import AdS4CFT3.StripThermalMutual
/-! Subleading wide-strip area: after the extensive Bekenstein–
Hawking term, a genuine finite constant remains, given by the
near-horizon calibrated integral. -/
noncomputable section
namespace AdS4CFT3.StripThermal
open Real Set MeasureTheory Filter
open scoped Topology

theorem width_upper {Z:ℝ}(hz:Z∈Ioo 0 1):
    width Z≤2*Z*StripRT.widthConstant/sqrt (black Z):=by
  have hb:=black_pos hz
  have M:IntegrableOn (fun t=>StripRT.turnSlope t/(sqrt (black Z))) (Ioo (0:ℝ) 1):=StripRT.slope_integrable.div_const _
  have le:=integral_mono_ae (slope_integrable_thermal hz) M (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hzt:Z*t∈Ioo 0 1:=⟨mul_pos hz.1 ht.1,(mul_lt_mul_of_pos_left ht.2 hz.1).trans_le (by simpa using hz.2.le)⟩
    have hbz: black Z≤black (Z*t):=by
      unfold black
      exact sub_le_sub_left (pow_le_pow_left₀ hzt.1.le (by nlinarith [mul_nonneg hz.1.le (sub_nonneg.mpr ht.2.le)]) 3) 1
    unfold slope
    exact div_le_div_of_nonneg_left (StripRT.turnSlope_nonneg t) (sqrt_pos.mpr hb) (sqrt_le_sqrt hbz))
  rw [integral_div] at le
  change (∫t in Ioo (0:ℝ) 1,slope Z t)≤StripRT.widthConstant/sqrt (black Z) at le
  unfold width
  calc 2*Z*(∫t in Ioo (0:ℝ) 1,slope Z t)≤2*Z*(StripRT.widthConstant/sqrt (black Z)):=
    mul_le_mul_of_nonneg_left le (mul_nonneg (by norm_num) hz.1.le)
    _=_:=by ring

theorem width_times_gap_bound {Z:ℝ}(hz:Z∈Ioo 0 1):
    0≤(1-Z)*width Z ∧ (1-Z)*width Z≤2*StripRT.widthConstant*sqrt (1-Z):=by
  have C:=StripRT.widthConstant_pos
  have hp:0<1-Z:=sub_pos.mpr hz.2
  have hb:1-Z≤black Z:=by
    unfold black
    have h:=mul_le_mul_of_nonneg_right (pow_le_one₀ hz.1.le hz.2.le : Z^2≤1) hz.1.le
    nlinarith
  have b:=sqrt_le_sqrt hb
  have p:=width_positive hz
  refine ⟨mul_nonneg hp.le p.le,?_⟩
  calc (1-Z)*width Z≤(1-Z)*(2*Z*StripRT.widthConstant/sqrt (black Z)):=
    mul_le_mul_of_nonneg_left (width_upper hz) hp.le
  _≤(1-Z)*(2*Z*StripRT.widthConstant/sqrt (1-Z)):=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) hz.1.le) C.le) (sqrt_pos.mpr hp) b) hp.le
  _=2*Z*StripRT.widthConstant*sqrt (1-Z):=by
    have sq:=sq_sqrt hp.le
    set S:=sqrt (1-Z)
    have sn:S≠0:=(sqrt_pos.mpr hp).ne'
    field_simp [sn]
    rw [←sq]
  _≤2*StripRT.widthConstant*sqrt (1-Z):=by
    nlinarith [mul_nonneg (mul_nonneg C.le (sqrt_nonneg (1-Z))) hp.le]

theorem width_gap_zero:
    Tendsto (fun Z=>(1-Z)*width Z) (𝓝[<]1) (𝓝 0):=by
  have h:ContinuousAt (fun Z:ℝ=>2*StripRT.widthConstant*sqrt (1-Z)) 1:=by fun_prop
  have H:=h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1))
  have H':Tendsto (fun Z:ℝ=>2*StripRT.widthConstant*sqrt (1-Z)) (𝓝[<]1) (𝓝 0):=by simpa using H
  apply squeeze_zero_norm' _ H'
  filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds (by norm_num:(0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with Z h1 h0
  have h:=width_times_gap_bound ⟨h0,h1⟩
  rw [Real.norm_eq_abs,abs_of_nonneg h.1];exact h.2

theorem offset_horizon_limit:
    Tendsto offset (𝓝[<]1) (𝓝 (offset 1)):=by
  let μ:=volume.restrict (Ioo (0:ℝ) 1)
  have E:∀ᶠ Z:ℝ in 𝓝[<]1,Z∈Ioo 0 1:=by
    filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds (by norm_num:(0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with Z z1 z0
    exact ⟨z0,z1⟩
  have d:=tendsto_integral_filter_of_dominated_convergence
    (μ:=μ) (F:=cal) (f:=cal 1) (fun _=> (1:ℝ))
    (Eventually.of_forall fun Z=>(show Measurable (cal Z) by unfold cal black;fun_prop).aestronglyMeasurable)
    (E.mono fun Z hZ=>by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs,abs_le];exact calibration_bounded hZ ht)
    (by dsimp [μ];simp)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have h:ContinuousAt (fun Z:ℝ=>cal Z t) 1:=by
          have bp:0<black t:=black_pos ht
          unfold cal black
          fun_prop (disch:=first | exact pow_ne_zero 2 ht.1.ne' | simpa [black] using (sqrt_pos.mpr bp).ne')
        exact h.tendsto.mono_left nhdsWithin_le_nhds)
  exact d

def thermalConstant:ℝ:=2*(offset 1-1)

theorem wide_constant:
    Tendsto (fun Z=>area Z-width Z) (𝓝[<]1) (𝓝 thermalConstant):=by
  have A:ContinuousAt (fun Z:ℝ=>(1+Z)/Z^2) 1:=by fun_prop (disch:=norm_num)
  have A1:=A.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1))
  have A2:Tendsto (fun Z:ℝ=>(1+Z)/Z^2) (𝓝[<]1) (𝓝 2):=by norm_num at A1;exact A1
  have B:ContinuousAt (fun Z:ℝ=>2/Z) 1:=by fun_prop (disch:=norm_num)
  have B1:=B.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1))
  have B2:Tendsto (fun Z:ℝ=>2/Z) (𝓝[<]1) (𝓝 2):=by norm_num at B1;exact B1
  have h:=(width_gap_zero.mul A2).add (B2.mul (offset_horizon_limit.sub_const 1))
  rw [zero_mul,zero_add] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds (by norm_num:(0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with Z h1 h0
  change (1-Z)*width Z*((1+Z)/Z^2)+2/Z*(offset Z-1)=area Z-width Z
  rw [area_width_identity ⟨h0,h1⟩]
  field_simp [h0.ne'];ring

theorem boundary_ir :
    Tendsto (fun w=>finiteEntropy w-w) atTop (𝓝 thermalConstant):=by
  have h:=wide_constant.comp depth_horizon
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with w hw
  change area (depth w)-width (depth w)=finiteEntropy w-w
  rw [(depth_spec hw).2,entropy_exact hw]

#print axioms width_gap_zero
#print axioms offset_horizon_limit
#print axioms boundary_ir
end AdS4CFT3.StripThermal
