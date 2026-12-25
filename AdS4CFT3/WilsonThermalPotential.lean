import AdS4CFT3.WilsonThermalScreening
/-! Connected static Wilson potential and disconnected two straight
worldsheets. Counterterms are the vacuum endpoint mass 1/z per
worldsheet. Horizon-normalized disconnected potential is -2. -/
noncomputable section
namespace AdS4CFT3.WilsonThermal
open Real Set Filter MeasureTheory
open scoped Topology

def offset (Z:ℝ):ℝ:=∫t in Ioo (0:ℝ) 1,calibration Z t
def slopeIntegral (Z:ℝ):ℝ:=∫t in Ioo (0:ℝ) 1,turnSlope Z t
def potential (Z:ℝ):ℝ:=2/Z*((∫t in Ioo (0:ℝ) 1,counter Z t (turnSlope Z t))-1)
def screenedPotential (Z:ℝ):ℝ:=potential Z+2

theorem calibration_bound_closed {Z t:ℝ}(hZ:Z∈Icc 0 1)(ht:t∈Ioo 0 1):
    -1≤calibration Z t ∧ calibration Z t≤0:=by
  have qb:=q_closed_bounds hZ ht
  have qp:q Z t<1:=qb.2.trans_lt (pow_lt_one₀ ht.1.le ht.2 (by norm_num : 2≠0))
  have pos:0<1-q Z t^2:=sub_pos.mpr (pow_lt_one₀ qb.1 qp (by norm_num))
  have s:=sq_sqrt pos.le
  have h1:sqrt (1-q Z t^2)≤1:=by
    nlinarith [sqrt_nonneg (1-q Z t^2)]
  have qt:q Z t^2≤t^4:=by
    nlinarith [mul_nonneg (sub_nonneg.mpr qb.2) (add_nonneg (sq_nonneg t) qb.1)]
  have t4:t^4≤t^2:=by
    nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr (pow_le_one₀ ht.1.le ht.2.le : t^2≤1))]
  have h2:1-t^2≤sqrt (1-q Z t^2):=by
    nlinarith [mul_nonneg (sqrt_nonneg (1-q Z t^2)) (sub_nonneg.mpr h1)]
  unfold calibration
  constructor
  · apply (le_div_iff₀ (sq_pos_of_pos ht.1)).mpr;linarith
  · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1) (sq_nonneg t)

theorem calibration_integrable {Z:ℝ}(hz:Z∈Icc 0 1):
    IntegrableOn (calibration Z) (Ioo (0:ℝ) 1):=by
  refine Measure.integrableOn_of_bounded (M:=1) (by simp)
    (show Measurable (calibration Z) by unfold calibration q black StripThermal.black;fun_prop).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨(calibration_bound_closed hz ht).1,(calibration_bound_closed hz ht).2.trans (by norm_num)⟩

theorem potential_identity {Z:ℝ}(hz:Z∈Ioo 0 1):
    potential Z=2/Z*(offset Z+sqrt (black Z)*slopeIntegral Z-1):=by
  have e:(∫t in Ioo (0:ℝ) 1,counter Z t (turnSlope Z t))=
      ∫t in Ioo (0:ℝ) 1,calibration Z t+sqrt (black Z)*turnSlope Z t:=by
    apply setIntegral_congr_fun measurableSet_Ioo;intro t ht
    exact (slope_saturates hz ht).symm
  unfold potential offset slopeIntegral
  rw [e,integral_add (calibration_integrable (Ioo_subset_Icc_self hz)) ((thermal_slope_integrable hz).const_mul _),integral_const_mul]

theorem slopeInt_continuous:ContinuousOn slopeIntegral (Icc 0 1):=by
  unfold slopeIntegral
  apply continuousOn_of_dominated (bound:=horizonWeight)
  · intro Z hZ
    exact (show Measurable (turnSlope Z) by unfold turnSlope q black StripThermal.black;fun_prop).aestronglyMeasurable
  · intro Z hZ
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact slope_closed_bound hZ ht
  · exact horizon_weight_integrable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact slope_continuous_closed ht

theorem offset_continuous:ContinuousOn offset (Icc 0 1):=by
  unfold offset
  apply continuousOn_of_dominated (bound:=fun _=> (1:ℝ))
  · intro Z hZ
    exact (show Measurable (calibration Z) by unfold calibration q black StripThermal.black;fun_prop).aestronglyMeasurable
  · intro Z hZ
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h:=calibration_bound_closed hZ ht
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨h.1,h.2.trans (by norm_num)⟩
  · exact integrableOn_const (by simp)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have bt (Z:ℝ)(hZ:Z∈Icc (0:ℝ) 1):0<black (Z*t):=by
      change 0<1-(Z*t)^3
      have h:Z*t≤t:=by nlinarith [mul_nonneg ht.1.le (sub_nonneg.mpr hZ.2)]
      exact sub_pos.mpr (pow_lt_one₀ (mul_nonneg hZ.1 ht.1.le) (h.trans_lt ht.2) (by norm_num))
    have Q:ContinuousOn (fun Z=>q Z t) (Icc 0 1):=by
      unfold q
      have C:Continuous (fun Z:ℝ=>sqrt (black Z)*t^2):=by unfold black StripThermal.black;fun_prop
      have D:Continuous (fun Z:ℝ=>sqrt (black (Z*t))):=by unfold black StripThermal.black;fun_prop
      exact C.continuousOn.div D.continuousOn (fun Z hZ=>(sqrt_pos.mpr (bt Z hZ)).ne')
    unfold calibration
    have h:ContinuousOn (fun Z:ℝ=>sqrt (1-(q Z t)^2)) (Icc 0 1):=
      continuous_sqrt.comp_continuousOn (continuousOn_const.sub (Q.pow 2))
    exact (h.sub (continuousOn_const (c:=(1:ℝ)))).div_const (t^2)

theorem offset_zero:offset 0=1-2*StripRT.widthConstant:=by
  have e:offset 0=(∫t in Ioo (0:ℝ) 1,StripRT.calibrationDensity t):=by
    unfold offset;apply setIntegral_congr_fun measurableSet_Ioo;intro t ht
    unfold calibration q black StripThermal.black StripRT.calibrationDensity
    simp only [zero_pow (by decide:3≠0),zero_mul,sub_zero,sqrt_one,one_mul,div_one]
    rw [←pow_mul]
    norm_num
    have sd:=sq_sqrt (StripRT.turnPositive ht).le
    field_simp [ht.1.ne',show 1+sqrt (1-t^4)≠0 by positivity]
    nlinarith
  rw [e,StripRT.integral_calibration]

theorem offset_one:offset 1=0:=by
  unfold offset
  have e:(fun t=>calibration 1 t)=fun _=>(0:ℝ):=by
    funext t
    unfold calibration q black StripThermal.black
    simp
  rw [e,integral_zero]

theorem integral_zero_eq:slopeIntegral 0=StripRT.widthConstant:=by
  unfold slopeIntegral StripRT.widthConstant;congr 1;funext t;exact slope_zero t
theorem integral_one_eq:slopeIntegral 1=0:=by simp [slopeIntegral,slope_one]

theorem potential_continuous:ContinuousOn potential (Ioo 0 1):=by
  have E:EqOn potential (fun Z=>2/Z*(offset Z+sqrt (black Z)*slopeIntegral Z-1)) (Ioo 0 1):=
    fun z hz=>potential_identity hz
  apply ContinuousOn.congr _ E
  have D:ContinuousOn (fun Z:ℝ=>2/Z) (Ioo 0 1):=
    continuousOn_const.div continuousOn_id (fun z h=>h.1.ne')
  apply D.mul
  exact (((offset_continuous.mono Ioo_subset_Icc_self).add
    ((show Continuous (fun Z=>sqrt (black Z)) by unfold black StripThermal.black;fun_prop).continuousOn.mul
      (slopeInt_continuous.mono Ioo_subset_Icc_self))).sub (continuousOn_const (c:=(1:ℝ))))

#print axioms potential_identity
#print axioms offset_continuous
#print axioms potential_continuous
end AdS4CFT3.WilsonThermal
