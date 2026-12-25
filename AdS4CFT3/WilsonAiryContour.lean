import AdS4CFT3.WilsonAiry
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-! # Identifying the Wilson Airy saddle with the fixed vertical contour
The real part of e^{z³/3−xz} on any vertical line Re z=a>0 has the same
integral. We prove contour motion by Cauchy–Riemann, with a locally uniform
Gaussian derivative majorant, and then evaluate on a=√x. -/
noncomputable section
namespace AdS4CFT3.Wilson
open Complex Filter MeasureTheory Set
open scoped Topology
def awave (x:ℝ)(z:ℂ):ℂ:=Complex.exp (z^3/3-(x:ℂ)*z)
def awD (x:ℝ)(z:ℂ):ℂ:=awave x z*(z^2-(x:ℂ))
def vert (a t:ℝ):ℂ:=(a:ℂ)+(t:ℂ)*I
private theorem wave_deriv (x:ℝ)(z:ℂ):HasDerivAt (awave x) (awD x z) z:=by
  have hp:=(((hasDerivAt_id z).pow 3).div_const (3:ℂ)).sub ((hasDerivAt_id z).const_mul (x:ℂ))
  convert hp.cexp using 1
  · rfl
  · simp [awave,awD] <;> ring
private theorem modwave (x a t:ℝ):‖awave x (vert a t)‖=Real.exp (a^3/3-x*a-a*t^2):=by
  rw [awave,Complex.norm_exp];congr 1
  simp [vert,pow_succ,Complex.div_re,Complex.mul_re,Complex.mul_im,Complex.normSq_ofNat];ring
private theorem coordinate (a t:ℝ):‖vert a t‖^2=a^2+t^2:=by
  rw [Complex.sq_norm];simp [vert,Complex.normSq_apply,Complex.mul_re,Complex.mul_im];ring
private theorem dA (x a t:ℝ):HasDerivAt (fun a:ℝ=>(awave x (vert a t)).re) (awD x (vert a t)).re a:=by
  have hv:HasDerivAt (fun a:ℝ=>vert a t) 1 a:=by simpa [vert] using (hasDerivAt_id a).ofReal_comp.add_const ((t:ℂ)*I)
  have h:=(wave_deriv x (vert a t)).scomp a hv
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt a (by simpa using h)
private theorem dT (x a t:ℝ):HasDerivAt (fun t:ℝ=>(awave x (vert a t)).im) (awD x (vert a t)).re t:=by
  have hv:HasDerivAt (vert a) I t:=by
    have h0:=((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (a:ℂ)
    change HasDerivAt (vert a) _ t at h0
    simpa using h0
  have h:=(wave_deriv x (vert a t)).scomp t hv
  have hh:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  simpa [Complex.smul_re,Complex.smul_im,smul_eq_mul,Function.comp_def,Complex.mul_im] using hh
private theorem wave_gauss {x a:ℝ}(ha:0<a):Integrable (fun t:ℝ=>awave x (vert a t)):=by
  apply ((integrable_exp_neg_mul_sq ha).const_mul (Real.exp (a^3/3-x*a))).mono'
  · have h:Continuous (fun t:ℝ=>awave x (vert a t)):=by unfold awave vert;fun_prop
    exact h.aestronglyMeasurable
  · apply Filter.Eventually.of_forall;intro t;rw [modwave,←Real.exp_add];apply Real.exp_le_exp.mpr;apply le_of_eq;ring
private theorem derivative_bound {x a A m:ℝ}(ha:m≤a)(hA:a≤A)(hm:0<m)(t:ℝ):
    ‖(awD x (vert a t)).re‖≤Real.exp (A^3/3+(abs x)*A)*((A^2+(abs x))*Real.exp (-m*t^2)+t^2*Real.exp (-m*t^2)) := by
  have h0:0≤a:=hm.le.trans ha
  have han:a^3≤A^3:=by gcongr
  have has:a^2≤A^2:=by gcongr
  have hp: -x*a≤(abs x)*A:=by
    calc -x*a≤(abs x)*a:=mul_le_mul_of_nonneg_right (neg_le_abs _) h0
         _≤_:=mul_le_mul_of_nonneg_left hA (abs_nonneg _)
  have hma:m*t^2≤a*t^2:=mul_le_mul_of_nonneg_right ha (sq_nonneg t)
  have he:Real.exp (a^3/3-x*a-a*t^2)≤Real.exp (A^3/3+(abs x)*A)*Real.exp (-m*t^2):=by
    rw [←Real.exp_add];apply Real.exp_le_exp.mpr;linarith
  have hZ:‖(vert a t)^2-(x:ℂ)‖≤A^2+(abs x)+t^2:=by
    calc _ ≤ ‖(vert a t)^2‖+‖(x:ℂ)‖:=norm_sub_le _ _
         _ ≤ _:=by rw [norm_pow,coordinate,Complex.norm_real,Real.norm_eq_abs];linarith
  calc
    _ ≤ ‖awD x (vert a t)‖:=Complex.abs_re_le_norm _
    _ = Real.exp (a^3/3-x*a-a*t^2)*‖(vert a t)^2-(x:ℂ)‖:=by rw [awD,norm_mul,modwave]
    _ ≤ (Real.exp (A^3/3+(abs x)*A)*Real.exp (-m*t^2))*(A^2+(abs x)+t^2):=mul_le_mul he hZ (norm_nonneg _) (by positivity)
    _ = _:=by ring
def airyLine (x a:ℝ):ℝ:=∫t:ℝ,(awave x (vert a t)).re
private theorem line_stationary (x:ℝ){a:ℝ}(ha:0<a):HasDerivAt (airyLine x) 0 a:=by
  let m:=a/2;let A:=a+1
  have hm:0<m:=by dsimp [m];positivity
  have hN:Ioo m A∈𝓝 a:=Ioo_mem_nhds (by dsimp [m];linarith) (by dsimp [A];linarith)
  let B:=fun t:ℝ=>Real.exp (A^3/3+(abs x)*A)*((A^2+(abs x))*Real.exp (-m*t^2)+t^2*Real.exp (-m*t^2))
  have hi2:Integrable (fun t:ℝ=>t^2*Real.exp (-m*t^2)):=by simpa using integrable_rpow_mul_exp_neg_mul_sq hm (by norm_num : (-1:ℝ)<2)
  have hi:Integrable B:=(((integrable_exp_neg_mul_sq hm).const_mul (A^2+(abs x))).add hi2).const_mul _
  have HC(y:ℝ):Continuous (fun t:ℝ=>(awD x (vert y t)).re):=by unfold awD awave vert;fun_prop
  have hc(y:ℝ):Continuous (fun t:ℝ=>(awave x (vert y t)).re):=by unfold awave vert;fun_prop
  obtain ⟨hid,hd⟩:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume) hN
    (F:=fun y:ℝ=>fun t:ℝ=>(awave x (vert y t)).re) (F':=fun y:ℝ=>fun t:ℝ=>(awD x (vert y t)).re)
    (Filter.Eventually.of_forall fun y=>(hc y).aestronglyMeasurable) (wave_gauss (x:=x) ha).re
    (HC a).aestronglyMeasurable (Filter.Eventually.of_forall fun t y hy=>derivative_bound hy.1.le hy.2.le hm t)
    hi (Filter.Eventually.of_forall fun t y _=>dA x y t)
  rw [integral_eq_zero_of_hasDerivAt_of_integrable (dT x a) hid (wave_gauss (x:=x) ha).im] at hd
  exact hd
theorem contour_independent (x:ℝ){a b:ℝ}(ha:0<a)(hb:0<b):airyLine x a=airyLine x b:=by
  exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0:ℝ)).isPreconnected
    (fun z hz=>(line_stationary x hz).differentiableAt.differentiableWithinAt)
    (fun z hz=>(line_stationary x hz).deriv) ha hb
private theorem saddle_re {x:ℝ}(hx:0<x)(t:ℝ):
    (awave x (vert (Real.sqrt x) t)).re=
    Real.exp (-(2/3:ℝ)*scale3 x)*Real.exp (-Real.sqrt x*t^2)*Real.cos (t^3/3) := by
  rw [awave,Complex.exp_re]
  have hae:((vert (Real.sqrt x) t)^3/3-(x:ℂ)*vert (Real.sqrt x) t).re=
      -(2/3:ℝ)*scale3 x-Real.sqrt x*t^2 := by
    simp [vert,scale3,pow_succ,Complex.div_re,Complex.mul_re,Complex.mul_im,Complex.normSq_ofNat]
    nlinarith only [congrArg (fun y:ℝ=>Real.sqrt x*y) (Real.sq_sqrt hx.le)]
  have hai:((vert (Real.sqrt x) t)^3/3-(x:ℂ)*vert (Real.sqrt x) t).im= -(t^3/3):=by
    simp [vert,pow_succ,Complex.div_im,Complex.mul_re,Complex.mul_im,Complex.normSq_ofNat]
    nlinarith only [congrArg (fun y:ℝ=>t*y) (Real.sq_sqrt hx.le)]
  rw [hae,hai,Real.cos_neg,sub_eq_add_neg,Real.exp_add];ring_nf
/-- Identification with the fixed Bromwich/Airy contour integral removes
any reliance on unproved deformation to a moving saddle. -/
theorem airy_fixed_contour {x:ℝ}(hx:0<x):airy x=airyLine x 1/(2*Real.pi) := by
  rw [contour_independent x zero_lt_one (Real.sqrt_pos.mpr hx),airyLine]
  simp_rw [saddle_re hx, mul_assoc,integral_const_mul]
  let f:=fun u:ℝ=>Real.exp (-u^2)*Real.cos (u^3/(3*(Real.sqrt x*fourth x)))
  have hq:0<fourth x:=Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx)
  have hq2:(fourth x)^2=Real.sqrt x:=Real.sq_sqrt (Real.sqrt_nonneg x)
  have hv:(fun t:ℝ=>Real.exp (-Real.sqrt x*t^2)*Real.cos (t^3/3))=fun t:ℝ=>f (fourth x*t):=by
    funext t;unfold f
    have hg:(fourth x*t)^3/(3*(Real.sqrt x*fourth x))=t^3/3:=by
      rw [mul_pow,←hq2];field_simp [hq.ne'] <;> ring
    rw [hg,mul_pow,hq2];ring_nf
  rw [hv,Measure.integral_comp_mul_left]
  unfold airy
  change _=Real.exp _*((abs (fourth x)⁻¹) • airyFluct x)/(2*Real.pi)
  rw [abs_of_pos (inv_pos.mpr hq),smul_eq_mul];field_simp [hq.ne',Real.pi_ne_zero] <;> ring
#print axioms contour_independent
#print axioms airy_fixed_contour
end AdS4CFT3.Wilson
