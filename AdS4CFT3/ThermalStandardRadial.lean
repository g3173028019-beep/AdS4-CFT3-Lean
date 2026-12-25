import AdS4CFT3.ThermalStandardCone

/-! The radial integration by parts on the full noncompact hyperbolic
slice is justified for the actual, non-compactly-supported spectral test. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology
noncomputable section

def radialCut (t σ:ℝ):ℝ:=1+2*(‖Complex.cosh (stripZ t σ)‖+‖Complex.cosh (stripZ t (-σ))‖)
lemma radialCut_ge (t σ:ℝ):1≤radialCut t σ:=by unfold radialCut;linarith [norm_nonneg (Complex.cosh (stripZ t σ)),norm_nonneg (Complex.cosh (stripZ t (-σ)))]
lemma unit_tail {c:ℂ}{h:ℝ}(H:0<h)(A:2*‖c‖≤h):‖unitRadial c h‖≤h⁻¹:=by
  have Q:=norm_sub_le ((h:ℂ)+c) c;rw[add_sub_cancel_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos H] at Q
  rw[unitRadial,norm_inv,norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
  apply inv_anti₀ H;linarith
lemma radialJump_tail (n:ℕ){t σ h:ℝ}(H:radialCut t σ≤h):‖radialJump n t σ h‖≤2*(h⁻¹)^n:=by
  let c:=Complex.cosh (stripZ t σ);let d:=Complex.cosh (stripZ t (-σ))
  have P:0<h:=lt_of_lt_of_le (by norm_num:0<(1:ℝ)) ((radialCut_ge _ _).trans H)
  have R:1+2*(‖c‖+‖d‖)≤h:=H
  have A:=unit_tail P (show 2*‖c‖≤h by linarith [norm_nonneg d]);have B:=unit_tail P (show 2*‖d‖≤h by linarith [norm_nonneg c])
  rw[radialJump,norm_mul,Complex.norm_I,one_mul];apply (norm_sub_le _ _).trans;simp only[norm_pow]
  change ‖unitRadial c h‖^n+‖unitRadial d h‖^n≤_;rw[two_mul]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) A n) (pow_le_pow_left₀ (norm_nonneg _) B n)
lemma stdTest_jump_tail (xi:ℝ)(n:ℕ){t σ h:ℝ}(H:radialCut t σ≤h):
    ‖stdTest xi h*radialJump n t σ h‖≤(2*Real.sqrt 2)*h^(1/2-(n:ℝ)):=by
  have P:1≤h:=(radialCut_ge _ _).trans H
  have HP:0<h:=lt_of_lt_of_le (by norm_num) P
  rw[norm_mul];apply (mul_le_mul (stdTest_growth xi P) (radialJump_tail n H) (norm_nonneg _) (by positivity)).trans
  rw[Real.rpow_sub HP,Real.rpow_natCast,←Real.sqrt_eq_rpow];simp only[inv_pow,div_eq_mul_inv];apply le_of_eq;ring
lemma stdTest_jump_int (xi:ℝ){t σ:ℝ}(ht:0<t)(hσ:σ∈Ioo 0 Real.pi):IntegrableOn (fun h=>stdTest xi h*radialJump 2 t σ h) (Ioi 1):=by
  let R:=radialCut t σ;have P:1≤R:=radialCut_ge _ _
  have G:Continuous (fun h=>stdTest xi h*radialJump 2 t σ h):=(stdTest_cont xi).mul (radialJump_smooth ht hσ 2).continuous
  rw[←Ioc_union_Ioi_eq_Ioi P];apply IntegrableOn.union
  · exact (G.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  · apply ((integrableOn_Ioi_rpow_of_lt (show (1/2-(2:ℕ):ℝ)< -1 by norm_num) (show 0<R by linarith)).const_mul (2*Real.sqrt 2)).mono' G.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with h H using stdTest_jump_tail xi 2 (le_of_lt (show R<h from H))
lemma stdTest_jump_top (xi t σ:ℝ):Tendsto (fun h=>stdTest xi h*radialJump 1 t σ h) atTop (𝓝 0):=by
  have L:Tendsto (fun h:ℝ=>(2*Real.sqrt 2)*h^(1/2-(1:ℕ):ℝ)) atTop (𝓝 0):=by
    simpa only[show (1/2-(1:ℕ):ℝ)= -(1/2) by norm_num,mul_zero] using (tendsto_rpow_neg_atTop (show (0:ℝ)<1/2 by norm_num)).const_mul (2*Real.sqrt 2)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr;apply squeeze_zero' (Eventually.of_forall fun h=>norm_nonneg (stdTest xi h*radialJump 1 t σ h)) _ L
  filter_upwards [eventually_ge_atTop (radialCut t σ)] with h H using stdTest_jump_tail xi 1 H

lemma fixed_slope_meas (xi σ t:ℝ):Measurable (slopeWindow xi σ t):=by
  unfold slopeWindow;apply (stdSlope_meas xi).mul;unfold cauchyWindow;fun_prop
lemma actual_slope_int (xi:ℝ){t σ:ℝ}(ht:0<t)(hσ:σ∈Ioo 0 Real.pi):IntegrableOn (slopeWindow xi σ t) (Ioi 1):=by
  let w:=weightedCauchy (coneCenter t σ) (coneWidth t σ)
  have W:IntegrableOn w (Ioi 0):=weightedCauchy_int (cone_pos_width ht hσ)
  have V:IntegrableOn w (Ioi 1):=W.mono_set (Ioi_subset_Ioi (by norm_num:0≤(1:ℝ)))
  have G:IntegrableOn (fun h=>slopeConst xi*w h) (Ioi 1):=V.const_mul _
  have H:∀ᵐ h∂volume.restrict (Ioi (1:ℝ)),‖slopeWindow xi σ t h‖≤slopeConst xi*w h:=by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (1:ℝ)) measurableSet_Ioi] with h H using slopeWindow_bound xi ht hσ H
  exact G.mono' (fixed_slope_meas xi σ t).aestronglyMeasurable H

lemma spectral_radial_primitive (xi:ℝ){t σ h:ℝ}(ht:0<t)(hσ:σ∈Ioo 0 Real.pi)(H:1<h):
    HasDerivAt (fun x=>stdTest xi x*radialJump 1 t σ x) (slopeWindow xi σ t h-2*(stdTest xi h*radialJump 2 t σ h)) h:=by
  have D:=((stdTest_deriv xi H).mul (radialJump_deriv ht hσ 1 h))
  apply D.congr_deriv
  change stdSlope xi h*radialJump 1 t σ h+stdTest xi h*(-2*(1:ℕ)*radialJump 2 t σ h)=_
  rw[radialJump_one ht hσ H.le,slopeWindow];simp only[Nat.cast_one];ring

lemma spectral_primitive_integral (xi:ℝ){t σ:ℝ}(ht:0<t)(hσ:σ∈Ioo 0 Real.pi):
    (∫h in Ioi (1:ℝ),slopeWindow xi σ t h-2*(stdTest xi h*radialJump 2 t σ h))=0-(stdTest xi 1*radialJump 1 t σ 1):=by
  have C:Continuous (fun x=>stdTest xi x*radialJump 1 t σ x):=(stdTest_cont xi).mul (radialJump_smooth ht hσ 1).continuous
  exact integral_Ioi_of_hasDerivAt_of_tendsto (a:=1) (f:=fun h=>stdTest xi h*radialJump 1 t σ h)
    (f':=fun h=>slopeWindow xi σ t h-2*(stdTest xi h*radialJump 2 t σ h))
    C.continuousAt.continuousWithinAt (fun _ H=>spectral_radial_primitive xi ht hσ H) ((actual_slope_int xi ht hσ).sub ((stdTest_jump_int xi ht hσ).const_mul 2)) (stdTest_jump_top xi t σ)

theorem spectral_radial_ibp (xi:ℝ){t σ:ℝ}(ht:0<t)(hσ:σ∈Ioo 0 Real.pi):
    2*(∫h in Ioi (1:ℝ),stdTest xi h*radialJump 2 t σ h)=Complex.ofReal (tipOrigin σ t)+slopeProj xi σ t:=by
  have V:=spectral_primitive_integral xi ht hσ
  rw[integral_sub (actual_slope_int xi ht hσ) ((stdTest_jump_int xi ht hσ).const_mul 2),integral_const_mul,stdTest_one,one_mul,radialJump_one ht hσ (le_refl _)] at V
  unfold slopeProj tipOrigin;linear_combination -V

#print axioms spectral_radial_ibp
end
end AdS4CFT3.Scalar.Thermal
