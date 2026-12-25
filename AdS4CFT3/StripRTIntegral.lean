import AdS4CFT3.StripRTCalibration
/-! # The finite renormalized strip integral.
The turning singularity is integrable and the UV subtraction is performed
exactly. A derivative identity relates the finite calibrated length to the
strip width, without any analytic continuation of a divergent beta integral. -/
noncomputable section
namespace AdS4CFT3.StripRT
open Real Set MeasureTheory Filter
open scoped Topology

def widthConstant:ℝ:=∫t in Ioo (0:ℝ) 1,turnSlope t
def calPrimitive (t:ℝ):ℝ:=-t^3/(1+sqrt (1-t^4))

theorem slope_integrable:IntegrableOn turnSlope (Ioo (0:ℝ) 1):=by
  have h:IntervalIntegrable (fun x:ℝ=>x^(-(1/2:ℝ))) volume 0 1:=intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h2:=h.comp_sub_left 1
  norm_num at h2
  replace h2:=h2.symm
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h2
  apply h2.mono' (by unfold turnSlope;apply Measurable.aestronglyMeasurable;fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have d:0<1-t:=sub_pos.mpr ht.2
  have ee:0<sqrt (1-t^4):=sqrt_pos.mpr (turnPositive ht)
  have q:t^2≤1:=pow_le_one₀ ht.1.le ht.2.le
  have p:t^4≤t:=by
    have h:=pow_le_one₀ (n:=3) ht.1.le ht.2.le
    calc t^4=t*t^3:=by ring
         _≤t*1:=mul_le_mul_of_nonneg_left h ht.1.le
         _=t:=mul_one _
  have dd:sqrt (1-t)≤sqrt (1-t^4):=sqrt_le_sqrt (by linarith)
  unfold turnSlope
  rw [Real.norm_of_nonneg (by positivity),Real.rpow_neg d.le,←Real.sqrt_eq_rpow]
  exact (div_le_div_of_nonneg_right q ee.le).trans (by simpa [one_div] using one_div_le_one_div_of_le (sqrt_pos.mpr d) dd)

theorem calibration_cont:Continuous calibrationDensity:=by
  unfold calibrationDensity
  exact (continuous_id.pow 2 |>.neg).div (continuous_const.add ((continuous_const.sub (continuous_id.pow 4)).sqrt)) (fun x=>by exact (add_pos_of_pos_of_nonneg zero_lt_one (sqrt_nonneg _)).ne')
theorem calibration_integrable:IntegrableOn calibrationDensity (Ioo (0:ℝ) 1):=
  (calibration_cont.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
theorem primitive_cont:Continuous calPrimitive:=by
  unfold calPrimitive
  exact (continuous_id.pow 3 |>.neg).div (continuous_const.add ((continuous_const.sub (continuous_id.pow 4)).sqrt)) (fun x=>by exact (add_pos_of_pos_of_nonneg zero_lt_one (sqrt_nonneg _)).ne')

theorem calPrimitive_eq {t:ℝ}(ht:t∈Ioo (0:ℝ) 1):
    calPrimitive t=(sqrt (1-t^4)-1)/t:=by
  have s:=Real.sq_sqrt (turnPositive ht).le
  unfold calPrimitive
  field_simp [ht.1.ne',show 1+sqrt (1-t^4)≠0 by positivity];nlinarith

theorem calPrimitive_derivative {t:ℝ}(ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt calPrimitive (-calibrationDensity t-2*turnSlope t) t:=by
  have h:=turnPositive ht
  have d:HasDerivAt (fun x:ℝ=>sqrt (1-x^4)) (-(4*t^3)/(2*sqrt (1-t^4))) t:=by
    have a:=((hasDerivAt_id' t).fun_pow 4).const_sub 1
    convert (a.sqrt h.ne') using 1 <;>ring
  have p:=((d.sub_const 1).fun_div (hasDerivAt_id' t) ht.1.ne')
  have eq:calPrimitive=ᶠ[𝓝 t] fun x=>(sqrt (1-x^4)-1)/x:=by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx;exact calPrimitive_eq hx
  apply (p.congr_of_eventuallyEq eq).congr_deriv
  rw [show calibrationDensity t=(sqrt (1-t^4)-1)/t^2 by
    unfold calibrationDensity;field_simp [ht.1.ne',show 1+sqrt (1-t^4)≠0 by positivity];nlinarith [Real.sq_sqrt h.le]]
  unfold turnSlope
  field_simp [ht.1.ne',(sqrt_pos.mpr h).ne'] <;> ring

theorem integral_calibration:
    (∫t in Ioo (0:ℝ) 1,calibrationDensity t)=1-2*widthConstant:=by
  have si:=slope_integrable
  have ci:=calibration_integrable
  have d:IntervalIntegrable (fun x=>-calibrationDensity x-2*turnSlope x) volume 0 1:=by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact ci.neg.sub (si.const_mul 2)
  have eq:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one primitive_cont.continuousOn (fun x hx=>calPrimitive_derivative hx) d
  have cs:IntervalIntegrable calibrationDensity volume 0 1:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 ci
  have ss:IntervalIntegrable turnSlope volume 0 1:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 si
  have es:(∫x in (0:ℝ)..1, -calibrationDensity x-2*turnSlope x)=(∫x in (0:ℝ)..1,-calibrationDensity x)-(∫x in (0:ℝ)..1,2*turnSlope x):=
    intervalIntegral.integral_sub (f:=fun x=> -calibrationDensity x) (g:=fun x=>2*turnSlope x) cs.neg (ss.const_mul 2)
  rw [es,intervalIntegral.integral_neg,intervalIntegral.integral_const_mul] at eq
  rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at eq
  unfold calPrimitive at eq;norm_num at eq
  unfold widthConstant;linarith

theorem widthConstant_pos:0<widthConstant:=by
  unfold widthConstant
  apply (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall turnSlope_nonneg) slope_integrable).2
  have h:Ioo (0:ℝ) 1⊆Function.support turnSlope:=by
    intro t ht;exact (div_pos (sq_pos_of_pos ht.1) (sqrt_pos.mpr (turnPositive ht))).ne'
  have eq:Function.support turnSlope ∩ Ioo (0:ℝ) 1=Ioo (0:ℝ) 1:=inter_eq_right.mpr h
  rw [eq,Real.volume_Ioo];norm_num

#print axioms slope_integrable
#print axioms integral_calibration
#print axioms widthConstant_pos
end AdS4CFT3.StripRT
