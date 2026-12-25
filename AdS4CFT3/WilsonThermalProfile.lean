import AdS4CFT3.WilsonThermalStationary
/-! The constructed Wilson branch is a genuine integrated shape with
its required boundary endpoints and vertical turning slope. -/
noncomputable section
namespace AdS4CFT3.WilsonThermal
open Real Set Filter MeasureTheory
open scoped Topology

def profile (Z t:ℝ):ℝ:=∫u in (0:ℝ)..t,turnSlope Z u

theorem profile_endpoints (Z:ℝ):
    profile Z 0=0 ∧ profile Z 1=slopeIntegral Z:=by
  unfold profile slopeIntegral
  constructor
  · simp
  · rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]

theorem profile_derivative {Z t:ℝ}(hz:Z∈Ioo 0 1)(ht:t∈Ioo 0 1):
    HasDerivAt (profile Z) (turnSlope Z t) t:=by
  have tz:Z*t∈Ioo 0 1:=⟨mul_pos hz.1 ht.1,(mul_lt_mul_of_pos_left ht.2 hz.1).trans_le (by simpa using hz.2.le)⟩
  have qp:=q_bounds hz ht
  have pos:0<1-q Z t^2:=sub_pos.mpr (pow_lt_one₀ qp.1.le qp.2 (by norm_num))
  have b:=StripThermal.black_pos tz
  have hcont:ContinuousAt (turnSlope Z) t:=by
    unfold turnSlope
    have C:ContinuousAt (q Z) t:=by unfold q black StripThermal.black;fun_prop (disch:=exact (sqrt_pos.mpr b).ne')
    exact C.div ((continuous_sqrt.continuousAt.comp (continuousAt_const.sub (C.pow 2))).mul
      (by unfold black StripThermal.black;fun_prop)) (mul_ne_zero (sqrt_pos.mpr pos).ne' (sqrt_pos.mpr b).ne')
  have H:IntervalIntegrable (turnSlope Z) volume 0 1:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 (thermal_slope_integrable hz)
  have hloc:IntervalIntegrable (turnSlope Z) volume 0 t:=H.mono_set (by rw [uIcc_of_le ht.1.le,uIcc_of_le zero_le_one];exact Icc_subset_Icc le_rfl ht.2.le)
  apply intervalIntegral.integral_hasDerivAt_right hloc
  · apply MeasureTheory.StronglyMeasurable.stronglyMeasurableAtFilter
    exact (show Measurable (turnSlope Z) by unfold turnSlope q black StripThermal.black;fun_prop).stronglyMeasurable
  · exact hcont

theorem vertical_turn {Z:ℝ}(hz:Z∈Ioo 0 1):
    Tendsto (turnSlope Z) (𝓝[<]1) atTop:=by
  let f:=fun t:ℝ=>sqrt (black (Z*t))*sqrt (gapBlack Z t)/(sqrt (black Z)*t^2)
  have b:=StripThermal.black_pos hz
  have H:ContinuousAt f 1:=by
    unfold f gapBlack black StripThermal.black
    fun_prop (disch:=first | simpa [black,StripThermal.black] using (sqrt_pos.mpr b).ne' | norm_num)
  have eq:f 1=0:=by unfold f gapBlack;norm_num
  have T:=H.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1))
  rw [eq] at T
  have T':Tendsto f (𝓝[<]1) (𝓝[>]0):=by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨T,?_⟩
    filter_upwards [near_one] with t ht
    have tz:Z*t∈Ioo 0 1:=⟨mul_pos hz.1 ht.1,(mul_lt_mul_of_pos_left ht.2 hz.1).trans_le (by simpa using hz.2.le)⟩
    have g:0<gapBlack Z t:=(sub_pos.mpr ht.2).trans_le (gap_lower hz ht)
    unfold f
    exact div_pos (mul_pos (sqrt_pos.mpr (StripThermal.black_pos tz)) (sqrt_pos.mpr g)) (mul_pos (sqrt_pos.mpr b) (sq_pos_of_pos ht.1))
  have L:=T'.inv_tendsto_nhdsGT_zero
  apply L.congr'
  filter_upwards [near_one] with t ht
  change (f t)⁻¹=turnSlope Z t
  rw [slope_exact hz ht]
  unfold f
  rw [inv_div]

#print axioms profile_derivative
#print axioms vertical_turn
end AdS4CFT3.WilsonThermal
