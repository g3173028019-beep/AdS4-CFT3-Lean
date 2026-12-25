import AdS4CFT3.StripThermalBound
noncomputable section
namespace AdS4CFT3.StripThermal
open Real Set Filter MeasureTheory
open scoped Topology
def width (Z:ℝ):ℝ:=2*Z*(∫t in Ioo (0:ℝ) 1,slope Z t)
def area (Z:ℝ):ℝ:=2/Z*((∫t in Ioo (0:ℝ) 1,counter Z t (slope Z t))-1)
def offset (Z:ℝ):ℝ:=∫t in Ioo (0:ℝ) 1,cal Z t

theorem cal_integrable {Z:ℝ}(hZ:Z∈Ioo 0 1):
    IntegrableOn (cal Z) (Ioo (0:ℝ) 1):=by
  apply Measure.integrableOn_of_bounded (M:=1)
  · simp
  · apply Measurable.aestronglyMeasurable;unfold cal black;fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs,abs_le];exact calibration_bounded hZ ht

theorem slope_integrable_thermal {Z:ℝ}(hZ:Z∈Ioo 0 1):
    IntegrableOn (slope Z) (Ioo (0:ℝ) 1):=by
  have hb:=black_pos hZ
  have m:IntegrableOn (fun t=>StripRT.turnSlope t*(sqrt (black Z))⁻¹) (Ioo (0:ℝ) 1):=
    StripRT.slope_integrable.mul_const _
  apply Integrable.mono' m
  · apply Measurable.aestronglyMeasurable;unfold slope black StripRT.turnSlope;fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hzt:Z*t∈Ioo 0 1:=⟨mul_pos hZ.1 ht.1,(mul_lt_mul_of_pos_left ht.2 hZ.1).trans_le (by simpa using hZ.2.le)⟩
    have hbz: black Z≤black (Z*t):=by
      unfold black
      exact sub_le_sub_left (pow_le_pow_left₀ hzt.1.le (by nlinarith [mul_nonneg hZ.1.le (sub_nonneg.mpr ht.2.le)]) 3) 1
    have hn:0≤StripRT.turnSlope t:=StripRT.turnSlope_nonneg t
    unfold slope
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg hn (sqrt_nonneg _))]
    rw [←div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hn (sqrt_pos.mpr hb) (sqrt_le_sqrt hbz)

theorem cal_offset_bound {Z:ℝ}(hZ:Z∈Ioo 0 1): -1≤offset Z ∧ offset Z≤1:=by
  have ci:=cal_integrable hZ
  have hi:IntegrableOn (fun _:ℝ=> (1:ℝ)) (Ioo (0:ℝ) 1):=by simp
  have hj:IntegrableOn (fun _:ℝ=> (-1:ℝ)) (Ioo (0:ℝ) 1):=by simp
  have L:=integral_mono_ae hj ci (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht;exact (calibration_bounded hZ ht).1)
  have H:=integral_mono_ae ci hi (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht;exact (calibration_bounded hZ ht).2)
  change (∫t in Ioo (0:ℝ) 1,(-1:ℝ))≤offset Z at L
  change offset Z≤(∫t in Ioo (0:ℝ) 1,(1:ℝ)) at H
  norm_num [Real.volume_Ioo] at L H
  exact ⟨L,H⟩

theorem area_width_identity {Z:ℝ}(hZ:Z∈Ioo 0 1):
    area Z=width Z/Z^2+2/Z*(offset Z-1):=by
  have eq:(∫t in Ioo (0:ℝ) 1,counter Z t (slope Z t))=
    ∫t in Ioo (0:ℝ) 1,cal Z t+slope Z t:=by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht;exact (calibration_eq hZ ht).symm
  unfold area width offset
  rw [eq,integral_add (cal_integrable hZ) (slope_integrable_thermal hZ)]
  field_simp [hZ.1.ne'] <;> ring

#print axioms slope_integrable_thermal
#print axioms cal_offset_bound
#print axioms area_width_identity
end AdS4CFT3.StripThermal
