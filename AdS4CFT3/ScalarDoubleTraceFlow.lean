import AdS4CFT3.ScalarDoubleTrace

/-! The two scaling limits of a relevant quadratic double-trace
deformation, including the leading local contact subtraction in the IR.
Tests need only the stated integrable spectral moment, not compact support. -/
namespace AdS4CFT3.Scalar
open AdS4CFT3.CFT Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

def robinPropagator (s f:ℝ)(ξ:E3):=1/robinWeight s f ξ
@[fun_prop] theorem robinPropagator_meas (s f:ℝ):Measurable (robinPropagator s f):=measurable_const.div (robinWeight_meas s f)
theorem spectralWeight_dilate {r:ℝ}(hr:0<r)(s:ℝ)(ξ:E3):spectralWeight s (r • ξ)=r^(2*s)*spectralWeight s ξ := by
  unfold spectralWeight dtnWeight physicalFrequencySq
  rw[norm_smul,Real.norm_of_nonneg hr.le,mul_pow,
    show π^2*(r^2*‖ξ‖^2)=r^2*(π^2*‖ξ‖^2) by ring,
    Real.mul_rpow (sq_nonneg _) (by positivity),←rpow_natCast r 2,←rpow_mul hr.le]
  norm_num;ring

theorem robin_UV_formula {s f r:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hr:0<r)(ξ:E3):
    r^(2*s)*robinPropagator s f (r • ξ)=1/(spectralWeight s ξ+f*r^(-(2*s))) := by
  have hR:=rpow_pos_of_pos hr (2*s)
  have hL:=spectralWeight_nonneg hs ht ξ
  unfold robinPropagator robinWeight;rw[spectralWeight_dilate hr,rpow_neg hr.le]
  have hD:0<r^(2*s)*spectralWeight s ξ+f:=by positivity
  have hD':0<spectralWeight s ξ+f*(r^(2*s))⁻¹:=by positivity
  field_simp[hR.ne',hD.ne',hD'.ne']

theorem robin_IR_formula {s f r:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hr:0<r)(ξ:E3):
    (robinPropagator s f (r • ξ)-1/f)/r^(2*s)=
      -spectralWeight s ξ/(f*(f+r^(2*s)*spectralWeight s ξ)) := by
  have hR:=rpow_pos_of_pos hr (2*s);have hL:=spectralWeight_nonneg hs ht ξ
  unfold robinPropagator robinWeight;rw[spectralWeight_dilate hr]
  have hD:0<r^(2*s)*spectralWeight s ξ+f:=by positivity
  rw[add_comm f];field_simp[hR.ne',hf.ne',hD.ne'];ring

theorem robin_UV_mode {s f:ℝ}(hs:0<s)(ht:s<1)(hf:0<f){ξ:E3}(hξ:ξ≠0):
    Tendsto (fun r:ℝ=>r^(2*s)*robinPropagator s f (r • ξ)) atTop (𝓝 (1/spectralWeight s ξ)) := by
  have hL:=dtnWeight_pos hs ht (frequency_pos hξ)
  have hl:Tendsto (fun r:ℝ=>spectralWeight s ξ+f*r^(-(2*s))) atTop (𝓝 (spectralWeight s ξ)):=by
    simpa only[mul_zero,add_zero] using ((tendsto_rpow_neg_atTop (show 0<2*s by positivity)).const_mul f).const_add (spectralWeight s ξ)
  apply (tendsto_const_nhds.div hl hL.ne').congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr using (robin_UV_formula hs ht hf hr ξ).symm

theorem robin_IR_mode {s f:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(ξ:E3):
    Tendsto (fun r:ℝ=>(robinPropagator s f (r • ξ)-1/f)/r^(2*s)) (𝓝[>]0) (𝓝 (-spectralWeight s ξ/f^2)) := by
  have hr:Tendsto (fun r:ℝ=>r^(2*s)) (𝓝[>]0) (𝓝 0):=by
    have H:=(continuousAt_rpow_const (0:ℝ) (2*s) (Or.inr (by positivity))).continuousWithinAt (s:=Ioi (0:ℝ))
    change Tendsto _ _ _ at H;simpa only [zero_rpow (show 2*s≠0 by positivity)] using H
  have hl:Tendsto (fun r:ℝ=>f*(f+r^(2*s)*spectralWeight s ξ)) (𝓝[>]0) (𝓝 (f^2)):=by
    simpa only[zero_mul,add_zero,pow_two] using (((hr.mul_const (spectralWeight s ξ)).const_add f).const_mul f)
  apply (tendsto_const_nhds.div hl (sq_pos_of_pos hf).ne').congr'
  filter_upwards [self_mem_nhdsWithin] with r hp using (robin_IR_formula hs ht hf hp ξ).symm

/-- UV: alternate quantization, approaching λ^{-1} after rescaling the
momentum. The proof directly controls continuum test integrals. -/
theorem robin_UV_test {s f:ℝ}(hs:0<s)(ht:s<1)(hf:0<f){T:E3→ℝ}(hT:Measurable T)
    (hi:Integrable (fun ξ:E3=>|T ξ|/spectralWeight s ξ)):
    Tendsto (fun r:ℝ=>∫ξ:E3,T ξ*(r^(2*s)*robinPropagator s f (r • ξ))) atTop (𝓝 (∫ξ:E3,T ξ/spectralWeight s ξ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ:E3=>|T ξ|/spectralWeight s ξ) ?_ ?_ hi ?_
  · filter_upwards with r
    have hd:Measurable (fun ξ:E3=>r • ξ):=by fun_prop
    have hg:Measurable (fun ξ:E3=>robinPropagator s f (r • ξ)):=(robinPropagator_meas s f).comp hd
    exact (hT.mul (hg.const_mul (r^(2*s)))).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    filter_upwards [volume.ae_ne (0:E3)] with ξ hx
    have hL:0<spectralWeight s ξ:=dtnWeight_pos hs ht (frequency_pos hx)
    have hp:0≤f*r^(-(2*s)):=mul_nonneg hf.le (rpow_nonneg hr.le _)
    have hden:0≤1/(spectralWeight s ξ+f*r^(-(2*s))):=one_div_nonneg.mpr (add_nonneg hL.le hp)
    rw[robin_UV_formula hs ht hf hr ξ,Real.norm_eq_abs,abs_mul,abs_of_nonneg hden]
    rw[div_eq_mul_one_div (|T ξ|)];apply mul_le_mul_of_nonneg_left _ (abs_nonneg _);exact one_div_le_one_div_of_le hL (by linarith)
  · filter_upwards [volume.ae_ne (0:E3)] with ξ hx
    simpa only[div_eq_mul_inv,one_div,one_mul] using (robin_UV_mode hs ht hf hx).const_mul (T ξ)

/-- IR: the identity contact term 1/f must be removed before the standard
quantization multiplier −λ/f² emerges. The test assumption concerns only
the nonlocal part: ∫|T|λ<∞, not separately ∫|T|<∞. -/
theorem robin_IR_test {s f:ℝ}(hs:0<s)(ht:s<1)(hf:0<f){T:E3→ℝ}(hT:Measurable T)
    (hi:Integrable (fun ξ:E3=>|T ξ| *spectralWeight s ξ)):
    Tendsto (fun r:ℝ=>∫ξ:E3,T ξ*((robinPropagator s f (r • ξ)-1/f)/r^(2*s))) (𝓝[>]0) (𝓝 (∫ξ:E3,T ξ*(-spectralWeight s ξ/f^2))) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ:E3=>|T ξ| *spectralWeight s ξ/f^2) ?_ ?_ (hi.div_const (f^2)) ?_
  · filter_upwards with r
    have hd:Measurable (fun ξ:E3=>r • ξ):=by fun_prop
    have hg:Measurable (fun ξ:E3=>robinPropagator s f (r • ξ)):=(robinPropagator_meas s f).comp hd
    exact (hT.mul ((hg.sub_const (1/f)).div_const (r^(2*s)))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with r hr
    filter_upwards with ξ
    have hp:0≤spectralWeight s ξ:=spectralWeight_nonneg hs ht ξ
    have hR:0≤r^(2*s):=rpow_nonneg (le_of_lt hr) _
    have hb:0≤r^(2*s)*spectralWeight s ξ:=mul_nonneg hR hp
    have hD:0<f*(f+r^(2*s)*spectralWeight s ξ):=by positivity
    rw[robin_IR_formula hs ht hf hr ξ,Real.norm_eq_abs,abs_mul,abs_div,abs_neg,abs_of_nonneg hp,abs_of_pos hD,mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact div_le_div_of_nonneg_left hp (sq_pos_of_pos hf) (by nlinarith[mul_nonneg hf.le hb])
  · exact Eventually.of_forall (fun ξ=>(robin_IR_mode hs ht hf ξ).const_mul (T ξ))

#print axioms robin_UV_test
#print axioms robin_IR_test
end
end AdS4CFT3.Scalar
