import AdS4CFT3.ThermalStripBounds

/-! Fourier analysis of the actual holomorphic Wightman kernel on every
interior horizontal line. Both vertical endcaps are proved to tend to zero. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology Interval
noncomputable section

lemma uIcc_abs_bound {y σ:ℝ}(hy:y∈uIcc 0 σ):|y|≤|σ|:=by
  by_cases h:0≤σ
  · rw[uIcc_of_le h] at hy;rw[abs_of_nonneg hy.1,abs_of_nonneg h];exact hy.2
  · have h':σ≤0:=le_of_not_ge h
    rw[uIcc_of_ge h'] at hy;rw[abs_of_nonpos hy.2,abs_of_nonpos h'];exact neg_le_neg hy.1

def lineWeight (d t:ℝ):ℝ:=(twocosh t)^(-d)
lemma norm_lineWeight (d t:ℝ):‖lineKernel d 0 t‖=lineWeight d t:=by
  rw[line_zero_real,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos (twocosh_pos _) _)]
  rfl
lemma lineWeight_int {d:ℝ}(hd:0<d):Integrable (lineWeight d):=by
  have h: (fun t:ℝ=>‖lineKernel d 0 t‖)=lineWeight d:=funext (norm_lineWeight d)
  rw[←h];exact (line_integrable hd 0).norm
lemma lineWeight_pos (d t:ℝ):0<lineWeight d t:=Real.rpow_pos_of_pos (twocosh_pos _) _
lemma lineWeight_top {d:ℝ}(hd:0<d):Tendsto (lineWeight d) atTop (𝓝 0):=by
  have h:Tendsto twocosh atTop atTop:=by
    apply tendsto_atTop_mono (f:=fun t:ℝ=>Real.exp (t/2)) _ (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<2)))
    intro t;unfold twocosh;rw[Real.cosh_eq];linarith[Real.exp_pos (-(t/2))]
  exact (tendsto_rpow_neg_atTop hd).comp h
lemma lineWeight_bot {d:ℝ}(hd:0<d):Tendsto (lineWeight d) atBot (𝓝 0):=by
  have E(t:ℝ):lineWeight d (-t)=lineWeight d t:=by simp[lineWeight,twocosh,neg_div]
  exact ((lineWeight_top hd).comp tendsto_neg_atBot_atTop).congr fun t=>E t

lemma stripZ_cont (y:ℝ):Continuous (fun t:ℝ=>stripZ t y):=by unfold stripZ;fun_prop
lemma one_line_bound {d σ y:ℝ}(hd:0<d)(hσ:|σ|<Real.pi)(hy:|y|≤|σ|)(ω r t:ℝ):
    ‖stripIntegrand d r ω (stripZ t y)‖≤stripConstant d ω |σ| * lineWeight d (t+r):=by
  apply le_trans (stripIntegrand_bound hd (abs_nonneg σ) hσ hy ω r t)
  apply mul_le_mul_of_nonneg_left _ (stripConstant_pos (abs_nonneg σ) hσ).le
  have H:=line_bound hd (t-r);rw[norm_lineWeight] at H
  exact mul_le_of_le_one_right (lineWeight_pos d (t+r)).le H

lemma shifted_line_integrable {d σ y:ℝ}(hd:0<d)(hσ:|σ|<Real.pi)(hy:|y|≤|σ|)(r ω:ℝ):
    Integrable (fun t:ℝ=>stripIntegrand d r ω (stripZ t y)):=by
  have C:Continuous (fun t:ℝ=>stripIntegrand d r ω (stripZ t y)):=by
    apply continuous_iff_continuousAt.mpr;intro t
    refine (stripIntegral_diff d r ω (z:=stripZ t y) (by simpa only[stripZ_im] using hy.trans_lt hσ)).continuousAt.comp (x:=t) (f:=fun t=>stripZ t y) (stripZ_cont y).continuousAt
  exact (((lineWeight_int hd).comp_add_right r).const_mul (stripConstant d ω |σ|)).mono' C.aestronglyMeasurable (Eventually.of_forall (one_line_bound hd hσ hy ω r))

def timeShifted (d r ω σ:ℝ):ℂ:=∫t:ℝ,oscillate ω t*stripPrimary d r (stripZ t σ)
lemma strip_weight (d r ω σ t:ℝ):
    stripIntegrand d r ω (stripZ t σ)=Complex.ofReal (Real.exp (-ω*σ))*(oscillate ω t*stripPrimary d r (stripZ t σ)):=by
  unfold stripIntegrand oscillate;rw[←mul_assoc,Complex.ofReal_exp,←Complex.exp_add];congr 2
  unfold stripZ;push_cast;linear_combination (ω:ℂ)*(σ:ℂ)*Complex.I_sq

/-- Time Fourier transform at each fixed spatial distance; the Boltzmann
weight follows from contour deformation of the actual two-point function. -/
theorem time_imaginary_shift {d σ:ℝ}(hd:0<d)(hσ:|σ|<Real.pi)(r ω:ℝ):
    timeShifted d r ω σ=Complex.ofReal (Real.exp (ω*σ))*timeShifted d r ω 0:=by
  let M:=fun t:ℝ=>stripConstant d ω |σ| * lineWeight d (t+r)
  have LM{l:Filter ℝ}(h:Tendsto (fun x:ℝ=>lineWeight d (x+r)) l (𝓝 0)):Tendsto M l (𝓝 0):=by simpa only[M,mul_zero] using h.const_mul (stripConstant d ω |σ|)
  have H:=shift_strip_integral (stripIntegrand d r ω) 0 σ M
    (fun z hz=>stripIntegral_diff d r ω ((uIcc_abs_bound hz).trans_lt hσ))
    (shifted_line_integrable hd hσ (by simpa using abs_nonneg σ : |(0:ℝ)|≤|σ|) r ω)
    (shifted_line_integrable hd hσ (le_refl _) r ω)
    (fun t y hy=>one_line_bound hd hσ (uIcc_abs_bound hy) ω r t)
    (LM ((lineWeight_bot hd).comp (tendsto_atBot_add_const_right _ r tendsto_id))) (LM ((lineWeight_top hd).comp (tendsto_atTop_add_const_right _ r tendsto_id)))
  simp_rw [strip_weight] at H;rw[integral_const_mul,integral_const_mul] at H
  change Complex.ofReal (Real.exp (-ω*0))*timeShifted d r ω 0=Complex.ofReal (Real.exp (-ω*σ))*timeShifted d r ω σ at H
  simp only[mul_zero,Real.exp_zero,Complex.ofReal_one,one_mul] at H
  rw[H,←mul_assoc,←Complex.ofReal_mul,←Real.exp_add];have E:ω*σ+-ω*σ=0:=by ring
  rw[E,Real.exp_zero,Complex.ofReal_one,one_mul]

#print axioms time_imaginary_shift
end
end AdS4CFT3.Scalar.Thermal
