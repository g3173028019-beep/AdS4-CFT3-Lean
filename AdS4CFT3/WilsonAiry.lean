import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic
/-! # The Airy saddle entering the half-BPS localized Wilson loop
We use the positive-axis steepest-descent contour integral, not an assumed
large-N asymptotic series. The Gaussian fluctuation integral tends to √π by
dominated convergence. For shifted Airy arguments the exponents must cancel
to o(1), not just at relative order; the proof keeps the exact square roots. -/
noncomputable section
namespace AdS4CFT3.Wilson
open Filter MeasureTheory Set
open scoped Topology
def fourth (x:ℝ):ℝ:=Real.sqrt (Real.sqrt x)
def scale3 (x:ℝ):ℝ:=x*Real.sqrt x
def airyFluct (x:ℝ):ℝ:=∫u:ℝ,Real.exp (-u^2)*Real.cos (u^3/(3*(Real.sqrt x*fourth x)))
/-- Positive real saddle representation of Ai(x), x>0; no extension to the
oscillatory negative axis is needed for the large-N result. -/
def airy (x:ℝ):ℝ:=Real.exp (-(2/3:ℝ)*scale3 x)/(2*Real.pi*fourth x)*airyFluct x
theorem airy_fluct_limit:Tendsto airyFluct atTop (𝓝 (Real.sqrt Real.pi)):=by
  have harg:Tendsto (fun x:ℝ=>3*(Real.sqrt x*fourth x)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop)).const_mul_atTop (by norm_num)
  have hd:Integrable (fun u:ℝ=>Real.exp (-u^2)):=by simpa using integrable_exp_neg_mul_sq (by norm_num:0<(1:ℝ))
  have h:Tendsto airyFluct atTop (𝓝 (∫u:ℝ,Real.exp (-u^2))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun u:ℝ=>Real.exp (-u^2))
    · exact Filter.Eventually.of_forall fun x=>(show Continuous (fun u:ℝ=>Real.exp (-u^2)*Real.cos (u^3/(3*(Real.sqrt x*fourth x)))) by fun_prop).aestronglyMeasurable
    · apply Filter.Eventually.of_forall;intro x;apply Filter.Eventually.of_forall;intro u
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)
    · exact hd
    · apply Filter.Eventually.of_forall;intro u
      have hu:Tendsto (fun x:ℝ=>u^3/(3*(Real.sqrt x*fourth x))) atTop (𝓝 0):=tendsto_const_nhds.div_atTop harg
      simpa using (Real.continuous_cos.continuousAt.tendsto.comp hu).const_mul (Real.exp (-u^2))
  have hi:(∫u:ℝ,Real.exp (-u^2))=Real.sqrt Real.pi:=by simpa using integral_gaussian (1:ℝ)
  rwa [hi] at h
theorem shifted_top (c:ℝ):Tendsto (fun x:ℝ=>x-c) atTop atTop:=by
  refine tendsto_atTop.mpr fun y=>?_ 
  filter_upwards [eventually_ge_atTop (y+c)] with x hx;linarith
private theorem sum_top (a b:ℝ):Tendsto (fun x:ℝ=>Real.sqrt (x-a)+Real.sqrt (x-b)) atTop atTop:=by
  apply tendsto_atTop_mono (f:=fun x:ℝ=>Real.sqrt (x-a)) (fun x=>le_add_of_nonneg_right (Real.sqrt_nonneg _))
  exact Real.tendsto_sqrt_atTop.comp (shifted_top a)
theorem shifted_sqrt_diff (a b:ℝ):
    Tendsto (fun x:ℝ=>Real.sqrt (x-a)-Real.sqrt (x-b)) atTop (𝓝 0) := by
  have h:Tendsto (fun x:ℝ=>(b-a)/(Real.sqrt (x-a)+Real.sqrt (x-b))) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (sum_top a b)
  apply h.congr';filter_upwards [eventually_gt_atTop a,eventually_gt_atTop b] with x ha hb
  apply (div_eq_iff (by positivity :Real.sqrt (x-a)+Real.sqrt (x-b)≠0)).mpr
  nlinarith only [Real.sq_sqrt (le_of_lt (sub_pos.mpr ha)),Real.sq_sqrt (le_of_lt (sub_pos.mpr hb))]
theorem root_gap (a b x:ℝ)(ha:a<x)(hb:b<x):
    (2/3:ℝ)*(scale3 (x-a)-scale3 (x-b)) =
    (b-a)*((Real.sqrt (x-a)+Real.sqrt (x-b))/2+
      (Real.sqrt (x-a)-Real.sqrt (x-b))^2/(6*(Real.sqrt (x-a)+Real.sqrt (x-b)))) := by
  let r:=Real.sqrt (x-a);let s:=Real.sqrt (x-b)
  have hr:r^2=x-a:=Real.sq_sqrt (le_of_lt (sub_pos.mpr ha))
  have hs:s^2=x-b:=Real.sq_sqrt (le_of_lt (sub_pos.mpr hb))
  have hp:r+s≠0:=by dsimp [r,s];positivity
  change (2/3:ℝ)*((x-a)*r-(x-b)*s)=(b-a)*((r+s)/2+(r-s)^2/(6*(r+s)))
  rw [←hr,←hs,show b-a=r^2-s^2 by linarith]
  field_simp [hp];ring
theorem exponent_remainder (a b:ℝ):
    Tendsto (fun x:ℝ=>(2/3:ℝ)*(scale3 (x-a)-scale3 (x-b))-(b-a)*Real.sqrt x) atTop (𝓝 0) := by
  have hr:=shifted_sqrt_diff a 0
  have hs:=shifted_sqrt_diff b 0
  simp only [sub_zero] at hr hs
  have hdiff:=shifted_sqrt_diff a b
  have hfrac:= (hdiff.pow 2).div_atTop ((sum_top a b).const_mul_atTop (by norm_num:0<(6:ℝ)))
  have h:=(((hr.add hs).div_const 2).add hfrac).const_mul (b-a)
  simp only [add_zero,zero_div,mul_zero] at h
  apply h.congr';filter_upwards [eventually_gt_atTop a,eventually_gt_atTop b] with x ha hb
  rw [root_gap a b x ha hb];ring
theorem shifted_fourth_ratio (a b:ℝ):
    Tendsto (fun x:ℝ=>fourth (x-a)/fourth (x-b)) atTop (𝓝 1):=by
  have h:Tendsto (fun x:ℝ=>1+(b-a)/(x-b)) atTop (𝓝 1):=by
    have h0:Tendsto (fun x:ℝ=>(b-a)/(x-b)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop (shifted_top b)
    simpa using h0.const_add 1
  have h':Tendsto (fun x:ℝ=>(x-a)/(x-b)) atTop (𝓝 1):=by
    apply h.congr';filter_upwards [eventually_gt_atTop b] with x hx
    field_simp [(sub_pos.mpr hx).ne'];ring
  have H:=Real.continuous_sqrt.continuousAt.tendsto.comp (Real.continuous_sqrt.continuousAt.tendsto.comp h')
  simp only [Real.sqrt_one] at H
  apply H.congr';filter_upwards [eventually_ge_atTop a] with x hx
  simp [fourth,Real.sqrt_div (sub_nonneg.mpr hx),Real.sqrt_div (Real.sqrt_nonneg _)]
theorem airy_shift_ratio {c:ℝ}(hc:0<c)(a b:ℝ):
    Tendsto (fun x:ℝ=>(airy (c*(x-b))/airy (c*(x-a)))/
      Real.exp (c*Real.sqrt c*(b-a)*Real.sqrt x)) atTop (𝓝 1) := by
  have hR: Tendsto (fun x:ℝ=>airyFluct (c*(x-b))/airyFluct (c*(x-a))) atTop (𝓝 1):=by
    simpa [Pi.div_def,Function.comp_def,Real.sqrt_ne_zero'.mpr Real.pi_pos] using
      (airy_fluct_limit.comp ((shifted_top b).const_mul_atTop hc)).div
        (airy_fluct_limit.comp ((shifted_top a).const_mul_atTop hc)) (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hE:=Real.continuous_exp.continuousAt.tendsto.comp ((exponent_remainder a b).const_mul (c*Real.sqrt c))
  simp only [mul_zero,Real.exp_zero] at hE
  have h:=(hE.mul (shifted_fourth_ratio a b)).mul hR
  simp only [mul_one] at h
  apply h.congr';filter_upwards [eventually_gt_atTop a,eventually_gt_atTop b] with x ha hb
  simp only [Function.comp_apply,airy,scale3,Real.sqrt_mul hc.le,fourth,Real.sqrt_mul (Real.sqrt_nonneg c)]
  have hA:Real.sqrt (Real.sqrt (x-a))≠0:=by positivity
  have hB:Real.sqrt (Real.sqrt (x-b))≠0:=by positivity
  have hc':Real.sqrt (Real.sqrt c)≠0:=by positivity
  by_cases hzero:airyFluct (c*(x-a))=0
  · simp [hzero]
  have he:Real.exp (c*Real.sqrt c*((2/3:ℝ)*((x-a)*Real.sqrt (x-a)-(x-b)*Real.sqrt (x-b))-(b-a)*Real.sqrt x))=
      Real.exp (-(2/3:ℝ)*(c*(x-b)*(Real.sqrt c*Real.sqrt (x-b))))/
        (Real.exp (-(2/3:ℝ)*(c*(x-a)*(Real.sqrt c*Real.sqrt (x-a))))*Real.exp (c*Real.sqrt c*(b-a)*Real.sqrt x)) := by
    rw [←Real.exp_add,←Real.exp_sub];congr 1;ring
  rw [he];field_simp [Real.pi_ne_zero,hA,hB,hc',hzero] <;> ring

/-- Exact algebraic decomposition, shared with the canonical subleading expansion. -/
theorem airy_ratio_factors {c:ℝ}(hc:0<c){a b x:ℝ}(ha:a<x)(hb:b<x):
    Real.exp (c*Real.sqrt c*((2/3:ℝ)*(scale3 (x-a)-scale3 (x-b))-(b-a)*Real.sqrt x))*
      (fourth (x-a)/fourth (x-b))*(airyFluct (c*(x-b))/airyFluct (c*(x-a)))=
      (airy (c*(x-b))/airy (c*(x-a)))/Real.exp (c*Real.sqrt c*(b-a)*Real.sqrt x):=by
  simp only [Function.comp_apply,airy,scale3,Real.sqrt_mul hc.le,fourth,Real.sqrt_mul (Real.sqrt_nonneg c)]
  have hA:Real.sqrt (Real.sqrt (x-a))≠0:=by positivity
  have hB:Real.sqrt (Real.sqrt (x-b))≠0:=by positivity
  have hc':Real.sqrt (Real.sqrt c)≠0:=by positivity
  by_cases hzero:airyFluct (c*(x-a))=0
  · simp [hzero]
  have he:Real.exp (c*Real.sqrt c*((2/3:ℝ)*((x-a)*Real.sqrt (x-a)-(x-b)*Real.sqrt (x-b))-(b-a)*Real.sqrt x))=
      Real.exp (-(2/3:ℝ)*(c*(x-b)*(Real.sqrt c*Real.sqrt (x-b))))/
        (Real.exp (-(2/3:ℝ)*(c*(x-a)*(Real.sqrt c*Real.sqrt (x-a))))*Real.exp (c*Real.sqrt c*(b-a)*Real.sqrt x)) := by
    rw [←Real.exp_add,←Real.exp_sub];congr 1;ring
  rw [he];field_simp [Real.pi_ne_zero,hA,hB,hc',hzero] <;> ring

#print axioms airy_fluct_limit
#print axioms exponent_remainder
#print axioms airy_shift_ratio
end AdS4CFT3.Wilson
