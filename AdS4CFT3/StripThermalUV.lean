import AdS4CFT3.StripThermalBoundaryLimits
/-! The genuine finite-temperature strip reproduces the vacuum inverse-
width coefficient in the short-strip limit, not from an assumed OPE. -/
noncomputable section
namespace AdS4CFT3.StripThermal
open Real Set MeasureTheory Filter
open scoped Topology

def slopeIntegral (Z:ℝ):ℝ:=∫t in Ioo (0:ℝ) 1,slope Z t

theorem cal_zero {t:ℝ}(ht:t∈Ioo 0 1):cal 0 t=StripRT.calibrationDensity t:=by
  unfold cal black StripRT.calibrationDensity
  simp
  have s:=sq_sqrt (StripRT.turnPositive ht).le
  field_simp [ht.1.ne',show 1+sqrt (1-t^4)≠0 by positivity]
  nlinarith

theorem cal_point_limit {t:ℝ}(ht:t∈Ioo 0 1):
    Tendsto (fun Z=>cal Z t) (𝓝[>]0) (𝓝 (StripRT.calibrationDensity t)):=by
  have C:ContinuousAt (fun Z:ℝ=>cal Z t) 0:=by
    unfold cal black
    fun_prop (disch:=first | exact pow_ne_zero 2 ht.1.ne' | norm_num)
  have H:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  rw [cal_zero ht] at H;exact H

theorem offset_vacuum_limit:
    Tendsto offset (𝓝[>]0) (𝓝 (1-2*StripRT.widthConstant)):=by
  let μ:=volume.restrict (Ioo (0:ℝ) 1)
  have E:∀ᶠ Z:ℝ in 𝓝[>]0,Z∈Ioo 0 1:=by
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num:(0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with Z z0 z1
    exact ⟨z0,z1⟩
  have d:=tendsto_integral_filter_of_dominated_convergence
    (μ:=μ) (F:=cal) (f:=StripRT.calibrationDensity) (fun _=> (1:ℝ))
    (Eventually.of_forall fun Z=>(show Measurable (cal Z) by unfold cal black;fun_prop).aestronglyMeasurable)
    (E.mono fun Z hZ=>by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs,abs_le];exact calibration_bounded hZ ht)
    (by dsimp [μ];simp)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht;exact cal_point_limit ht)
  change Tendsto offset (𝓝[>]0) (𝓝 (∫t in Ioo (0:ℝ) 1,StripRT.calibrationDensity t)) at d
  rw [StripRT.integral_calibration] at d;exact d

theorem slope_point_limit {t:ℝ}(ht:t∈Ioo 0 1):
    Tendsto (fun Z=>slope Z t) (𝓝[>]0) (𝓝 (StripRT.turnSlope t)):=by
  have C:ContinuousAt (fun Z:ℝ=>slope Z t) 0:=by
    unfold slope black
    fun_prop (disch:=norm_num)
  have H:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  simpa [slope,black] using H

theorem slope_vacuum_limit:
    Tendsto slopeIntegral (𝓝[>]0) (𝓝 StripRT.widthConstant):=by
  let μ:=volume.restrict (Ioo (0:ℝ) 1)
  have E:∀ᶠ Z:ℝ in 𝓝[>]0,Z∈Ioo 0 (1/2):=by
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num:(0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds] with Z z0 z1
    exact ⟨z0,z1⟩
  have d:=tendsto_integral_filter_of_dominated_convergence
    (μ:=μ) (F:=slope) (f:=StripRT.turnSlope) (slope (1/2))
    (Eventually.of_forall fun Z=>(show Measurable (slope Z) by unfold slope black StripRT.turnSlope;fun_prop).aestronglyMeasurable)
    (E.mono fun Z hZ=>by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have n:0≤slope Z t:=div_nonneg (StripRT.turnSlope_nonneg t) (sqrt_nonneg _)
      rw [Real.norm_eq_abs,abs_of_nonneg n]
      exact slope_mono hZ.1.le hZ.2.le (by norm_num) ht)
    (slope_integrable_thermal (by norm_num : (1/2:ℝ)∈Ioo 0 1))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht;exact slope_point_limit ht)
  exact d

theorem width_area_uv:
    Tendsto (fun Z=>width Z*area Z) (𝓝[>]0) (𝓝 (-4*StripRT.widthConstant^2)):=by
  have h:=((slope_vacuum_limit.const_mul 4).mul
    ((offset_vacuum_limit.add slope_vacuum_limit).sub_const 1))
  have e:4*StripRT.widthConstant*(1-2*StripRT.widthConstant+StripRT.widthConstant-1)= -4*StripRT.widthConstant^2:=by ring
  rw [e] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num:(0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with Z z0 z1
  have hz:Z∈Ioo (0:ℝ) 1:=⟨z0,z1⟩
  have eq:(∫t in Ioo (0:ℝ) 1,counter Z t (slope Z t))=
    ∫t in Ioo (0:ℝ) 1,cal Z t+slope Z t:=by
    apply setIntegral_congr_fun measurableSet_Ioo;intro t ht;exact (calibration_eq hz ht).symm
  unfold slopeIntegral offset width area
  rw [eq,integral_add (cal_integrable hz) (slope_integrable_thermal hz)]
  field_simp [hz.1.ne'];ring

theorem boundary_uv :
    Tendsto (fun w=>w*finiteEntropy w) (𝓝[>]0) (𝓝 (-4*StripRT.widthConstant^2)):=by
  have h:=width_area_uv.comp depth_boundary
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  change width (depth w)*area (depth w)=w*finiteEntropy w
  rw [(depth_spec hw).2,entropy_exact hw]

#print axioms offset_vacuum_limit
#print axioms slope_vacuum_limit
#print axioms boundary_uv
end AdS4CFT3.StripThermal
