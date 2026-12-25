import AdS4CFT3.ThermalRetardedLimit

/-! Exceptional Δ=1: the timelike power-law discontinuity vanishes
pointwise but the commutator survives as a delta supported precisely on the
future optical null cone. Its coefficient is obtained from the same strip
regulator, not from distributional analytic continuation in Δ. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology UpperHalfPlane
noncomputable section

def cauchyWindow (a b h:ℝ):ℝ:=b/((h-a)^2+b^2)
def coneCenter (t σ:ℝ):ℝ:= -Real.cosh t*Real.cos σ
def coneWidth (t σ:ℝ):ℝ:=Real.sinh t*Real.sin σ

lemma stripPrimary_one (r:ℝ)(z:ℂ):stripPrimary 1 r z=(2*(Complex.cosh z+Complex.ofReal (Real.cosh r)))⁻¹:=by
  let a:=(z+(r:ℂ))/2;let b:=(z-(r:ℂ))/2
  have A:a+b=z:=by unfold a b;ring
  have B:a-b=(r:ℂ):=by unfold a b;ring
  have G:stripCosh (z+(r:ℂ))*stripCosh (z-(r:ℂ))=2*(Complex.cosh z+Complex.ofReal (Real.cosh r)):=by
    calc _=2*(Complex.cosh (a+b)+Complex.cosh (a-b)):=by rw[Complex.cosh_add,Complex.cosh_sub];unfold stripCosh a b;ring
         _=_:=by rw[A,B,Complex.ofReal_cosh]
  unfold stripPrimary stripBlock;simp only[Complex.ofReal_neg,Complex.ofReal_one,Complex.cpow_neg_one,←mul_inv,G]

lemma complex_cylinder_cosh (t σ:ℝ):Complex.cosh (stripZ t σ)=Complex.ofReal (Real.cosh t*Real.cos σ)+Complex.ofReal (Real.sinh t*Real.sin σ)*I:=by
  rw[stripZ,Complex.cosh_add,Complex.cosh_mul_I,Complex.sinh_mul_I,←Complex.ofReal_cosh,←Complex.ofReal_cos,←Complex.ofReal_sinh,←Complex.ofReal_sin];push_cast;ring

lemma inv_jump (a b:ℝ)(hb:0<b):I*((2*((a:ℂ)+(b:ℂ)*I))⁻¹-(2*((a:ℂ)-(b:ℂ)*I))⁻¹)=Complex.ofReal (b/(a^2+b^2)):=by
  let X:ℂ:=(a:ℂ)+(b:ℂ)*I;let Y:ℂ:=(a:ℂ)-(b:ℂ)*I
  have D:X*Y=Complex.ofReal (a^2+b^2):=by unfold X Y;push_cast;linear_combination -(b:ℂ)^2*Complex.I_sq
  have G:Complex.ofReal (a^2+b^2)≠0:=Complex.ofReal_ne_zero.mpr (by positivity)
  have W:X*Y≠0:=D ▸ G;have NX:=left_ne_zero_of_mul W;have NY:=right_ne_zero_of_mul W
  change I*((2*X)⁻¹-(2*Y)⁻¹)=_
  rw[Complex.ofReal_div,←D]
  field_simp [NX,NY];unfold X Y;linear_combination -((2:ℂ)*(b:ℂ))*Complex.I_sq

/-- At Δ=1 the regulated jump is exactly a Cauchy kernel in h=cosh r.
Hyperbolic polar area is dθ dh, so this is the physical delta coordinate. -/
theorem conformal_regulator (t r σ:ℝ)(hb:0<coneWidth t σ):
    I*(stripPrimary 1 r (stripZ t σ)-stripPrimary 1 r (stripZ t (-σ)))=
    Complex.ofReal (cauchyWindow (coneCenter t σ) (coneWidth t σ) (Real.cosh r)):=by
  rw[stripPrimary_one,stripPrimary_one,complex_cylinder_cosh,complex_cylinder_cosh,Real.cos_neg,Real.sin_neg]
  have P:Complex.ofReal (Real.cosh t*Real.cos σ)+Complex.ofReal (Real.sinh t*Real.sin σ)*I+(Real.cosh r:ℂ)=Complex.ofReal (Real.cosh r-coneCenter t σ)+(coneWidth t σ:ℂ)*I:=by unfold coneCenter coneWidth;push_cast;ring
  have M:Complex.ofReal (Real.cosh t*Real.cos σ)+Complex.ofReal (Real.sinh t*(-Real.sin σ))*I+(Real.cosh r:ℂ)=Complex.ofReal (Real.cosh r-coneCenter t σ)-(coneWidth t σ:ℂ)*I:=by unfold coneCenter coneWidth;push_cast;ring
  rw[P,M,inv_jump _ _ hb];rfl

lemma cauchy_rescale {a b:ℝ}(hb:0<b)(F:ℝ→ℂ):
    (∫h:ℝ,F h*Complex.ofReal (cauchyWindow a b h))=∫y:ℝ,F (a+b*y)*Complex.ofReal ((1+y^2)⁻¹):=by
  let g:=fun h:ℝ=>F h*Complex.ofReal (cauchyWindow a b h)
  have L:=Measure.integral_comp_mul_left (fun h:ℝ=>g (a+h)) b
  have R:=integral_add_left_eq_self g a (μ:=volume)
  simp only[R,abs_of_pos (inv_pos.mpr hb),Complex.real_smul] at L
  have Q(y:ℝ):(b:ℂ)*g (a+b*y)=F (a+b*y)*Complex.ofReal ((1+y^2)⁻¹):=by
    have U:b*cauchyWindow a b (a+b*y)=(1+y^2)⁻¹:=by
      unfold cauchyWindow;rw[show (a+b*y-a)^2+b^2=b^2*(1+y^2) by ring];field_simp[hb.ne',show (1+y^2:ℝ)≠0 by positivity] <;> ring
    rw[←U,Complex.ofReal_mul];unfold g;ring
  simp_rw[←Q,integral_const_mul,L,←mul_assoc,←Complex.ofReal_mul,mul_inv_cancel₀ hb.ne',Complex.ofReal_one,one_mul];rfl

/-- Cauchy approximation with arbitrary shrinking positive width and moving
centre. Only actual continuity at the target is needed: discontinuous
domain cutoffs elsewhere are permitted. -/
theorem cauchy_moving_delta {ι:Type*}{l:Filter ι}[l.IsCountablyGenerated]
    {A B:ι→ℝ}{h₀:ℝ}(HA:Tendsto A l (𝓝 h₀))(HB:Tendsto B l (𝓝 0))(hB:∀ᶠ i in l,0<B i)
    {F:ℝ→ℂ}(hF:Measurable F)(C:ℝ)(H:∀x,‖F x‖≤C)(hc:ContinuousAt F h₀):
    Tendsto (fun i=>∫h:ℝ,F h*Complex.ofReal (cauchyWindow (A i) (B i) h)) l (𝓝 (F h₀*(Real.pi:ℂ))):=by
  have I:(∫y:ℝ,F h₀*Complex.ofReal ((1+y^2)⁻¹))=F h₀*(Real.pi:ℂ):=by rw[integral_const_mul,complex_integral_real,integral_univ_inv_one_add_sq]
  rw[←I]
  have T:Tendsto (fun i=>∫y:ℝ,F (A i+B i*y)*Complex.ofReal ((1+y^2)⁻¹)) l (𝓝 (∫y:ℝ,F h₀*Complex.ofReal ((1+y^2)⁻¹))):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun y:ℝ=>C*(1+y^2)⁻¹) _ _ (integrable_inv_one_add_sq.const_mul C)
    · filter_upwards with y
      have D:Tendsto (fun i=>A i+B i*y) l (𝓝 h₀):=by simpa only[zero_mul,add_zero] using HA.add (HB.mul_const y)
      exact (hc.tendsto.comp D).mul_const _
    · filter_upwards with i;exact ((hF.comp (by fun_prop)).mul (Complex.measurable_ofReal.comp (by fun_prop))).aestronglyMeasurable
    · filter_upwards with i;filter_upwards with y;rw[norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity:(0:ℝ)≤(1+y^2)⁻¹)]
      exact mul_le_mul_of_nonneg_right (H _) (by positivity)
  apply T.congr';filter_upwards [hB] with i h using (cauchy_rescale (a:=A i) h F).symm

/-- Nonzero null-cone measure, tested against arbitrary bounded radial
functions continuous only at the light cone, in the future of the source.
The lower limit h=1 (r=0) is retained; no artificial full-line cone. -/
theorem conformal_cone_delta {t:ℝ}(ht:0<t){F:ℝ→ℂ}(hF:Measurable F)(C:ℝ)(H:∀h,‖F h‖≤C)(hc:ContinuousAt F (Real.cosh t)):
    Tendsto (fun σ=>∫h in Ioi (1:ℝ),F h*Complex.ofReal (cauchyWindow (coneCenter t σ) (coneWidth t σ) h))
      (𝓝[<] Real.pi) (𝓝 (F (Real.cosh t)*(Real.pi:ℂ))):=by
  let f:ℝ→ℂ:=(Ioi (1:ℝ)).indicator F;have H0:1<Real.cosh t:=Real.one_lt_cosh.mpr ht.ne'
  have P:f (Real.cosh t)=F (Real.cosh t):=indicator_of_mem H0 _
  have S:ContinuousAt f (Real.cosh t):=hc.congr_of_eventuallyEq (by filter_upwards [Ioi_mem_nhds H0] with v hv;exact indicator_of_mem hv _)
  have J:C≥0:=(norm_nonneg (F 1)).trans (H 1)
  have B(x:ℝ):‖f x‖≤C:=by by_cases h:1<x;rw[show f x=F x from indicator_of_mem h _];exact H x;rw[show f x=0 from indicator_of_notMem h _,norm_zero];exact J
  have L:∀ᶠ σ in 𝓝[<] Real.pi,0<coneWidth t σ:=by filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with σ h;exact mul_pos (Real.sinh_pos_iff.mpr ht) (Real.sin_pos_of_pos_of_lt_pi h.1 h.2)
  have A:Tendsto (coneCenter t) (𝓝[<] Real.pi) (𝓝 (Real.cosh t)):=by
    have K:Continuous (coneCenter t):=by unfold coneCenter;fun_prop
    simpa [coneCenter] using K.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=Real.pi) (s:=Iio Real.pi))
  have Z:Tendsto (coneWidth t) (𝓝[<] Real.pi) (𝓝 0):=by
    have K:Continuous (coneWidth t):=by unfold coneWidth;fun_prop
    simpa [coneWidth] using K.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=Real.pi) (s:=Iio Real.pi))
  have R:=cauchy_moving_delta A Z L (hF.indicator measurableSet_Ioi) C B S;rw[indicator_of_mem H0] at R
  apply R.congr';filter_upwards with σ
  rw[←integral_indicator measurableSet_Ioi];apply integral_congr_ae;filter_upwards with h
  by_cases Q:1<h
  · rw[indicator_of_mem Q,indicator_of_mem Q]
  · rw[indicator_of_notMem Q,indicator_of_notMem Q,zero_mul]

#print axioms conformal_regulator
#print axioms conformal_cone_delta
end
end AdS4CFT3.Scalar.Thermal
