import AdS4CFT3.StripThermalOffsetDeriv
/-! Integration by parts for the genuine calibrated area functional.
The finite boundary term is -1, proved with the same UV counterdensity
bound, not assigned by analytic continuation. -/
noncomputable section
namespace AdS4CFT3.StripThermal
open Real Set Filter MeasureTheory
open scoped Topology
def boundaryFunc (Z t:ℝ):ℝ:=(sqrt (1-t^4)/sqrt (black (Z*t))-1)/t

theorem boundary_derivative {Z t:ℝ}(hZ:Z∈Ioo 0 1)(ht:t∈Ioo 0 1):
    HasDerivAt (boundaryFunc Z) (Z*calD Z t-cal Z t-2*slope Z t) t:=by
  have hz:Z*t∈Ioo 0 1:=⟨mul_pos hZ.1 ht.1,(mul_lt_mul_of_pos_left ht.2 hZ.1).trans_le (by simpa using hZ.2.le)⟩
  have hb:=black_pos hz
  have hq:=StripRT.turnPositive ht
  have A:HasDerivAt (fun t:ℝ=>1-t^4) (-4*t^3) t:=by
    convert ((hasDerivAt_id' t).pow 4).const_sub 1 using 1 <;> ring
  have B:HasDerivAt (fun t:ℝ=>black (Z*t)) (-3*Z^3*t^2) t:=by
    unfold black
    convert (((hasDerivAt_id' t).const_mul Z).pow 3).const_sub 1 using 1 <;> ring
  have h:=((A.sqrt hq.ne').fun_div (B.sqrt hb.ne') (sqrt_pos.mpr hb).ne').sub_const 1
  have D:=h.fun_div (hasDerivAt_id' t) ht.1.ne'
  convert D using 1
  · unfold boundaryFunc;rfl
  · unfold calD cal slope StripRT.turnSlope
    set Q:=sqrt (1-t^4)
    set B:=sqrt (black (Z*t))
    have bn:B≠0:=(sqrt_pos.mpr hb).ne'
    have qn:Q≠0:=(sqrt_pos.mpr hq).ne'
    field_simp [bn,qn,ht.1.ne'] <;> ring

theorem boundary_endpoints {Z:ℝ}(hZ:Z∈Ioo 0 1):
    boundaryFunc Z 0=0 ∧ boundaryFunc Z 1= -1:=by
  unfold boundaryFunc
  simp

theorem boundary_continuous {Z:ℝ}(hZ:Z∈Ioo 0 1):
    ContinuousOn (boundaryFunc Z) (Icc 0 1):=by
  intro t ht
  by_cases h0:t=0
  · subst t
    have hL:Tendsto (fun t:ℝ=>boundaryFunc Z t) (𝓝[Icc (0:ℝ) 1]0) (𝓝 0):=by
      apply squeeze_zero_norm' _ (tendsto_id.mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num:(0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with x hx hx1
      rcases eq_or_lt_of_le hx.1 with e|hxp
      · rw [←e,(boundary_endpoints hZ).1];simp
      · have h:=calibration_bounded hZ ⟨hxp,hx1⟩
        have ee:boundaryFunc Z x=x*cal Z x:=by unfold boundaryFunc cal;field_simp [hxp.ne']
        rw [ee,Real.norm_eq_abs,abs_mul,abs_of_pos hxp]
        calc x*|cal Z x|≤x*1:=mul_le_mul_of_nonneg_left (abs_le.mpr h) hxp.le
          _=x:=mul_one _
    change Tendsto (boundaryFunc Z) (𝓝[Icc (0:ℝ) 1]0) (𝓝 (boundaryFunc Z 0))
    rw [(boundary_endpoints hZ).1]
    exact hL
  · have pos:0<t:=lt_of_le_of_ne ht.1 (Ne.symm h0)
    have zt:Z*t∈Ioo 0 1:=⟨mul_pos hZ.1 pos,(mul_le_mul_of_nonneg_left ht.2 hZ.1.le).trans_lt (by simpa using hZ.2)⟩
    apply ContinuousAt.continuousWithinAt
    unfold boundaryFunc black
    have hb:1-(Z*t)^3≠0:=(black_pos zt).ne'
    fun_prop (disch:=first | exact h0 | exact (sqrt_pos.mpr (black_pos zt)).ne')

theorem offset_relation {Z:ℝ}(hZ:Z∈Ioo 0 1):
    Z*offsetD Z-offset Z+1=2*(∫t in Ioo (0:ℝ) 1,slope Z t):=by
  have cd:IntegrableOn (calD Z) (Ioo (0:ℝ) 1):=by
    let r:ℝ:=(1+Z)/2
    have hr:r∈Ioo 0 1:=⟨by dsimp [r];linarith [hZ.1],by dsimp [r];linarith [hZ.2]⟩
    have H:Z∈Ioo 0 r:=⟨hZ.1,by dsimp [r];linarith [hZ.2]⟩
    refine Measure.integrableOn_of_bounded (M:=3/(2*(sqrt (black r))^3)) (by simp)
      (show Measurable (calD Z) by unfold calD black;fun_prop).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact calD_bound hr H ht
  have ci:=cal_integrable hZ
  have si:=slope_integrable_thermal hZ
  have i:IntervalIntegrable (fun t=>Z*calD Z t-cal Z t-2*slope Z t) volume 0 1:=by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact ((cd.const_mul Z).sub ci).sub (si.const_mul 2)
  have e:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (boundary_continuous hZ)
    (fun t ht=>boundary_derivative hZ ht) i
  rw [(boundary_endpoints hZ).1,(boundary_endpoints hZ).2,sub_zero,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at e
  have hh := integral_sub ((cd.const_mul Z).sub ci) (si.const_mul 2)
  have gg := integral_sub (cd.const_mul Z) ci
  simp only [Pi.sub_apply] at hh gg
  rw [hh,gg,integral_const_mul,integral_const_mul] at e
  unfold offsetD offset
  linarith

#print axioms boundary_derivative
#print axioms offset_relation
end AdS4CFT3.StripThermal
