import AdS4CFT3.WilsonCanonicalSaddle
/-! # A quantified Gaussian fluctuation remainder for canonical Wilson loops
An explicit integrable third Gaussian moment gains x^{-3/4}; hence the Airy
fluctuation cannot pollute the canonical x^{-1/2} coefficient. -/
noncomputable section
namespace AdS4CFT3.Wilson
open Filter MeasureTheory
open scoped Topology
def fluctScale (x:ℝ):ℝ:=3*(Real.sqrt x*fourth x)
def thirdMoment:ℝ:=∫u:ℝ,|u^3*Real.exp (-u^2)|
theorem airy_fluct_error {x:ℝ}(hx:0<x):
    |airyFluct x-Real.sqrt Real.pi|≤(fluctScale x)⁻¹*thirdMoment := by
  let g:=fun u:ℝ=>Real.exp (-u^2)
  let v:=fun u:ℝ=>u^3/(fluctScale x)
  have hg:Integrable g:=by simpa [g] using integrable_exp_neg_mul_sq (by norm_num:0<(1:ℝ))
  have hf:Integrable (fun u=>g u*Real.cos (v u)):=by
    apply hg.mono'
    · have h:Continuous (fun u=>g u*Real.cos (v u)):=by dsimp [v,g];fun_prop
      exact h.aestronglyMeasurable
    · apply Filter.Eventually.of_forall;intro u
      simp only [g,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)
  have h3:Integrable (fun u:ℝ=>u^3*Real.exp (-u^2)):=by
    simpa using integrable_rpow_mul_exp_neg_mul_sq (by norm_num:0<(1:ℝ)) (by norm_num:(-1:ℝ)<3)
  have hi:(∫u:ℝ,g u)=Real.sqrt Real.pi:=by simpa [g] using integral_gaussian (1:ℝ)
  have hd:0<fluctScale x:=by unfold fluctScale fourth;positivity
  change |(∫u:ℝ,g u*Real.cos (v u))-Real.sqrt Real.pi|≤_
  rw [←hi,←integral_sub hf hg]
  have he (u:ℝ):‖g u*Real.cos (v u)-g u‖≤(fluctScale x)⁻¹*|u^3*Real.exp (-u^2)|:=by
    rw [show g u*Real.cos (v u)-g u=g u*(Real.cos (v u)-1) by ring,Real.norm_eq_abs,abs_mul]
    dsimp only [g];rw [abs_of_pos (Real.exp_pos _)]
    have hh:=Real.abs_cos_sub_cos_le (v u) 0;simp only [Real.cos_zero,sub_zero] at hh
    calc _ ≤ Real.exp (-u^2)*|v u|:=mul_le_mul_of_nonneg_left hh (Real.exp_nonneg _)
         _ = _:=by dsimp only [v];rw [abs_div,abs_of_pos hd,abs_mul,abs_of_pos (Real.exp_pos _)];ring
  have hh:=norm_integral_le_of_norm_le (h3.abs.const_mul (fluctScale x)⁻¹) (Filter.Eventually.of_forall he)
  simpa only [Real.norm_eq_abs,integral_const_mul,thirdMoment] using hh
private theorem ratio_shift (a:ℝ):
    Tendsto (fun x:ℝ=>Real.sqrt x/Real.sqrt (x-a)) atTop (𝓝 1):=by
  simpa only [one_div,inv_div,inv_one] using (shifted_root_ratio a).inv₀ one_ne_zero
private theorem fluct_scaled {c:ℝ}(hc:0<c)(a:ℝ):
    Tendsto (fun x:ℝ=>Real.sqrt x*(fluctScale (c*(x-a)))⁻¹) atTop (𝓝 0):=by
  have hq:Tendsto (fun x:ℝ=>fourth (c*(x-a))) atTop atTop:=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp ((shifted_top a).const_mul_atTop hc))
  have h:=(ratio_shift a).div_atTop (hq.const_mul_atTop (show 0<3*Real.sqrt c by positivity))
  apply h.congr';filter_upwards [eventually_gt_atTop a] with x hx
  rw [fluctScale,Real.sqrt_mul hc.le]
  field_simp [show Real.sqrt (x-a)≠0 by positivity,show Real.sqrt c≠0 by positivity] <;> ring
theorem fluct_jet {c:ℝ}(hc:0<c)(a:ℝ):
    SqrtJet (fun x=>airyFluct (c*(x-a))/Real.sqrt Real.pi) 0:=by
  have hp:0<Real.sqrt Real.pi:=Real.sqrt_pos.mpr Real.pi_pos
  constructor
  · simpa [Function.comp_def,hp.ne'] using (airy_fluct_limit.comp ((shifted_top a).const_mul_atTop hc)).div_const (Real.sqrt Real.pi)
  · have h:=(fluct_scaled hc a).mul_const (thirdMoment/Real.sqrt Real.pi)
    simp only [zero_mul] at h
    apply squeeze_zero_norm' _ h
    filter_upwards [eventually_gt_atTop a] with x hx
    have he:=airy_fluct_error (mul_pos hc (sub_pos.mpr hx))
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),
      show airyFluct (c*(x-a))/Real.sqrt Real.pi-1=(airyFluct (c*(x-a))-Real.sqrt Real.pi)/Real.sqrt Real.pi by field_simp [hp.ne'],
      abs_div,abs_of_pos hp]
    calc _ ≤ Real.sqrt x*((fluctScale (c*(x-a)))⁻¹*thirdMoment/Real.sqrt Real.pi):=by gcongr
         _ = _:=by ring
#print axioms airy_fluct_error
#print axioms fluct_jet
end AdS4CFT3.Wilson
