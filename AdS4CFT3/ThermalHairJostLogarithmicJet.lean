import AdS4CFT3.ThermalHairJostBFCoefficients
import Mathlib.Analysis.Calculus.LHopital

/-!
# Determining the finite BF response from the limiting Lagrange current

A mere limit for ψ/f loses the finite AdS response at a double
indicial root. If r log²r times its derivative has limit j, the
next coefficient of the quotient is exactly −j/log r. The complex
statement is derived by applying real l'Hôpital to both quadratures;
no analytic continuation assumption is made.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Jost
open Set Filter Real
open scoped Topology

lemma real_log_correction {y d : ℝ→ℝ} {u q : ℝ}
    (Y : Tendsto y atTop (𝓝 u)) (D : ∀ᶠ x in atTop,HasDerivAt y (d x) x)
    (K : Tendsto (fun x=>x*(Real.log x)^2*d x) atTop (𝓝 q)) :
    Tendsto (fun x=>Real.log x*(y x-u)) atTop (𝓝 (-q)) := by
  have f:=D.mono (fun _ j=>j.sub_const u)
  have g:∀ᶠ x : ℝ in atTop,HasDerivAt (fun t=>(Real.log t)⁻¹) (-x⁻¹/(Real.log x)^2) x:=by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x e
    exact Real.hasDerivAt_inv_log (zero_lt_one.trans e).ne' e.ne' (by linarith)
  have n:∀ᶠ x : ℝ in atTop,-x⁻¹/(Real.log x)^2≠0:=by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x e
    exact div_ne_zero (neg_ne_zero.mpr (inv_ne_zero (zero_lt_one.trans e).ne')) (pow_ne_zero 2 (Real.log_pos e).ne')
  have k:Tendsto (fun x=>d x/(-x⁻¹/(Real.log x)^2)) atTop (𝓝 (-q)):=by
    apply K.neg.congr'; filter_upwards [eventually_gt_atTop (1:ℝ)] with x e
    field_simp [(zero_lt_one.trans e).ne',(Real.log_pos e).ne'] <;> ring
  have h:=HasDerivAt.lhopital_zero_atTop f g n (by simpa using Y.sub_const u) (tendsto_inv_atTop_zero.comp tendsto_log_atTop) k
  apply h.congr'; filter_upwards with x
  simp [div_eq_mul_inv,mul_comm]

lemma complex_log_correction {Y D : ℝ→ℂ} {u q : ℂ}
    (C : Tendsto Y atTop (𝓝 u)) (d : ∀ᶠ x in atTop,HasDerivAt Y (D x) x)
    (K : Tendsto (fun x : ℝ=>(x:ℂ)*(logC x)^2*D x) atTop (𝓝 q)) :
    Tendsto (fun x=>logC x*(Y x-u)) atTop (𝓝 (-q)) := by
  have re : ∀ᶠ x in atTop,HasDerivAt (fun t=>(Y t).re) (D x).re x:=
    d.mono (fun x e=>Complex.reCLM.hasFDerivAt.comp_hasDerivAt x e)
  have im : ∀ᶠ x in atTop,HasDerivAt (fun t=>(Y t).im) (D x).im x:=
    d.mono (fun x e=>Complex.imCLM.hasFDerivAt.comp_hasDerivAt x e)
  have kr:Tendsto (fun x=>x*(Real.log x)^2*(D x).re) atTop (𝓝 q.re):=by
    have j:=Complex.continuous_re.continuousAt.tendsto.comp K
    simpa only [Function.comp_def,logC,←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using j
  have ki:Tendsto (fun x=>x*(Real.log x)^2*(D x).im) atTop (𝓝 q.im):=by
    have j:=Complex.continuous_im.continuousAt.tendsto.comp K
    simpa only [Function.comp_def,logC,←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] using j
  have r:=real_log_correction (Complex.continuous_re.continuousAt.tendsto.comp C) re kr
  have i:=real_log_correction (Complex.continuous_im.continuousAt.tendsto.comp C) im ki
  have lr:=Complex.continuous_ofReal.continuousAt.tendsto.comp r
  have li:=Complex.continuous_ofReal.continuousAt.tendsto.comp i
  have mix:=lr.add (li.mul_const Complex.I)
  have e:((-q.re:ℝ):ℂ)+((-q.im:ℝ):ℂ)*Complex.I= -q:=by apply Complex.ext <;> simp
  rw [e] at mix; apply mix.congr'
  filter_upwards with x
  change ((Real.log x*((Y x).re-u.re):ℝ):ℂ)+((Real.log x*((Y x).im-u.im):ℝ):ℂ)*Complex.I=_
  apply Complex.ext <;> simp [logC,Complex.mul_re,Complex.mul_im] <;> ring

#print axioms complex_log_correction
end AdS4CFT3.Scalar.Thermal.Jost
