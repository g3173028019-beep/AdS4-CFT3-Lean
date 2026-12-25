import AdS4CFT3.StripThermalDivergence
noncomputable section
namespace AdS4CFT3.StripThermal
open Real Set Filter MeasureTheory
open scoped Topology

theorem log_integral {Z:ℝ}(hZ:Z∈Ioo (1/2) 1):
    (∫t in (1/2:ℝ)..Z,1/(20*(1-t)))=(log (1/2)-log (1-Z))/20:=by
  have cont:ContinuousOn (fun t:ℝ=>1/(20*(1-t))) (uIcc (1/2) Z):=by
    refine (continuousOn_const (c:=(1:ℝ))).div (show ContinuousOn (fun t:ℝ => (20:ℝ)*(1-t)) _ by fun_prop) ?_
    rw [uIcc_of_le hZ.1.le]
    intro t ht
    exact mul_ne_zero (by norm_num : (20:ℝ)≠0) (sub_pos.mpr (ht.2.trans_lt hZ.2)).ne'
  have cc:ContinuousOn (fun t:ℝ=> -log (1-t)/20) (Icc (1/2) Z):=by
    apply ContinuousOn.div_const
    apply ContinuousOn.neg
    apply ContinuousOn.log (by fun_prop)
    intro t ht;exact (sub_pos.mpr (ht.2.trans_lt hZ.2)).ne'
  have der(t:ℝ)(ht:t∈Ioo (1/2) Z):HasDerivAt (fun t:ℝ=> -log (1-t)/20) (1/(20*(1-t))) t:=by
    have hz:1-t≠0:=(sub_pos.mpr (ht.2.trans hZ.2)).ne'
    have h:=(((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)).log hz).neg.div_const 20
    convert h using 1 <;>simp only [Pi.sub_apply] <;>field_simp [hz] <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hZ.1.le cc der cont.intervalIntegrable]
  norm_num <;>ring

theorem width_log_lower {Z:ℝ}(hZ:Z∈Ioo (1/2) 1):
    (log (1/2)-log (1-Z))/20≤width Z:=by
  have hz:Z∈Ioo (0:ℝ) 1:=⟨by linarith [hZ.1],hZ.2⟩
  have hi:=slope_integrable_thermal hz
  have hs (t:ℝ):0≤slope Z t:=div_nonneg (StripRT.turnSlope_nonneg t) (sqrt_nonneg _)
  have hc:ContinuousOn (fun t:ℝ=>1/(20*(1-t))) (uIcc (1/2) Z):=by
    refine (continuousOn_const (c:=(1:ℝ))).div (show ContinuousOn (fun t:ℝ => (20:ℝ)*(1-t)) _ by fun_prop) ?_
    rw [uIcc_of_le hZ.1.le];intro t ht
    exact mul_ne_zero (by norm_num : (20:ℝ)≠0) (sub_pos.mpr (ht.2.trans_lt hZ.2)).ne'
  have hsi:IntervalIntegrable (slope Z) volume (1/2) Z:=by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hZ.1.le]
    exact hi.mono_set (Ioo_subset_Ioo (by norm_num) hZ.2.le)
  have L:=intervalIntegral.integral_mono_on hZ.1.le hc.intervalIntegrable hsi (fun t ht=>horizon_slope_lower hz ht)
  rw [log_integral hZ,intervalIntegral.integral_of_le hZ.1.le,integral_Ioc_eq_integral_Ioo] at L
  have M:=setIntegral_mono_set hi (ae_of_all _ hs) ((Ioo_subset_Ioo (by norm_num : (0:ℝ)≤1/2) hZ.2.le).eventuallySubset)
  have non:0≤∫t in Ioo (0:ℝ) 1,slope Z t:=integral_nonneg hs
  unfold width
  linarith [mul_nonneg (show 0≤2*Z-1 by linarith [hZ.1]) non]

theorem one_minus_left : Tendsto (fun Z:ℝ=>1-Z) (𝓝[<]1) (𝓝[>]0):=by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h:ContinuousAt (fun Z:ℝ=>1-Z) 1:=by fun_prop
    have H:=h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1))
    simpa using H
  · filter_upwards [self_mem_nhdsWithin] with Z hZ
    exact sub_pos.mpr (show Z<1 from hZ)

theorem width_diverges : Tendsto width (𝓝[<]1) atTop:=by
  have h:Tendsto (fun Z:ℝ=>log (1-Z)) (𝓝[<]1) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp one_minus_left
  apply tendsto_atTop.2
  intro M
  have ev:=h.eventually (eventually_le_atBot (log (1/2)-20*M))
  filter_upwards [ev,self_mem_nhdsWithin,(eventually_gt_nhds (by norm_num : (1/2:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with z hlog h1 h0
  have l:=width_log_lower ⟨h0,h1⟩
  linarith

#print axioms width_log_lower
#print axioms width_diverges
end AdS4CFT3.StripThermal
