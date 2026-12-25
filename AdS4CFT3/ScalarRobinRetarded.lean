import AdS4CFT3.ScalarRobinCausal
import AdS4CFT3.ScalarRobinLorentz
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex

/-! The pole-free Lorentzian function is actually the Fourier/Laplace
transform of a causal distribution, not merely a formally Wick-rotated
function. The distribution is the time derivative of a bounded continuous
primitive, so its support and transform are controlled at every 0<s<1. -/
namespace AdS4CFT3.Scalar.RobinSpectral
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section

def laplace (g:ℝ→ℝ)(z:ℂ):ℂ:=∫t in Ioi (0:ℝ),Complex.exp (-z*t)*(g t:ℂ)
private def lapFn (g:ℝ→ℝ)(z:ℂ)(t:ℝ):ℂ:=Complex.exp (-z*t)*(g t:ℂ)
private def lapD (g:ℝ→ℝ)(z:ℂ)(t:ℝ):ℂ:=Complex.exp (-z*t)* (-(t:ℂ))*(g t:ℂ)
private theorem lapFn_norm (g:ℝ→ℝ)(z:ℂ)(t:ℝ):‖lapFn g z t‖=exp (-z.re*t)*‖g t‖ := by simp[lapFn,Complex.norm_exp,Complex.mul_re]
private theorem lapD_norm (g:ℝ→ℝ)(z:ℂ){t:ℝ}(ht:0<t):‖lapD g z t‖=exp (-z.re*t)*t*‖g t‖ := by simp[lapD,Complex.norm_exp,Complex.mul_re,abs_of_pos ht]
private theorem right_open:IsOpen {z:ℂ|0<z.re}:=isOpen_lt continuous_const Complex.continuous_re

private theorem laplace_deriv {g:ℝ→ℝ}(hg:Continuous g){M:ℝ}(hM:∀t,‖g t‖≤M){z:ℂ}(hz:0<z.re):
    HasDerivAt (laplace g) (∫t in Ioi (0:ℝ),lapD g z t) z := by
  let d:=z.re/2;have hd:0<d:=half_pos hz;let S:Set ℂ:={w|d<w.re}
  let μ:=volume.restrict (Ioi (0:ℝ))
  have hS:S∈𝓝 z:=(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show d<z.re by unfold d;linarith)
  have hI:Integrable (fun t:ℝ=>exp (-z.re*t)*M) μ:=(integrableOn_exp_mul_Ioi (neg_neg_of_pos hz) 0).mul_const M
  have hI':Integrable (fun t:ℝ=>t*exp (-d*t)*M) μ:=by
    have H:=integrableOn_rpow_mul_exp_neg_mul_rpow (s:=(1:ℝ)) (p:=(1:ℝ)) (by norm_num) (by norm_num) hd
    simpa only[rpow_one] using H.mul_const M
  have hX:Integrable (lapFn g z) μ:=hI.mono' (by unfold lapFn;fun_prop) (Eventually.of_forall (fun t=>by rw[lapFn_norm];exact mul_le_mul_of_nonneg_left (hM t) (exp_pos _).le))
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=lapFn g) (F':=lapD g) (μ:=μ) (s:=S) (bound:=fun t=>t*exp (-d*t)*M) hS
    (Eventually.of_forall (fun w=>by unfold lapFn;fun_prop)) hX (by unfold lapD;fun_prop) _ hI' _).2
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    intro w (hw:d<w.re);rw[lapD_norm g w ht,mul_comm t (exp _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hw.le) ht.le)) ht.le) (hM t) (norm_nonneg _) (mul_nonneg (exp_pos _).le ht.le)
  · apply Eventually.of_forall;intro t w _
    have H:=(((((hasDerivAt_id w).neg).mul_const (t:ℂ)).cexp).mul_const (g t:ℂ))
    simpa only[lapFn,lapD,Pi.neg_apply,neg_one_mul,id_eq] using! H

theorem laplace_analytic {g:ℝ→ℝ}(hg:Continuous g){M:ℝ}(hM:∀t,‖g t‖≤M){z:ℂ}(hz:0<z.re):
    AnalyticAt ℂ (laplace g) z :=
  (show DifferentiableOn ℂ (laplace g) {w:ℂ|0<w.re} from fun _ hw=>(laplace_deriv hg hM hw).differentiableAt.differentiableWithinAt).analyticAt (right_open.mem_nhds hz)

private theorem right_identity (F G:ℂ→ℂ)(ha:AnalyticOnNhd ℂ F {z:ℂ|0<z.re})(hb:AnalyticOnNhd ℂ G {z:ℂ|0<z.re})
    (he:∀x:ℝ,0<x→F (x:ℂ)=G (x:ℂ)) : EqOn F G {z:ℂ|0<z.re} := by
  apply ha.eqOn_of_preconnected_of_frequently_eq hb (convex_halfSpace_re_gt 0).isPreconnected (z₀:=(1:ℂ)) (by norm_num)
  have h: Tendsto (fun x:ℝ=>(x:ℂ)) (𝓝[>] (1:ℝ)) (𝓝[≠] (1:ℂ)):=by
    apply tendsto_nhdsWithin_iff.mpr;constructor
    · exact (Complex.continuous_ofReal.tendsto (1:ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change (x:ℂ)≠1;exact_mod_cast (show x≠1 from (show 1<x from hx).ne')
  apply h.frequently
  have hx:∀ᶠ x:ℝ in 𝓝[>]1,1<x:=self_mem_nhdsWithin
  exact (hx.mono (fun x hx=>he x (by linarith[(show 1<x from hx)]))).frequently

/-- For **every complex energy** in the upper half plane, it is the
Fourier–Laplace transform of the distributional derivative of a bounded,
continuous time primitive that vanishes for all nonpositive times. -/
theorem retarded_transform {s f c q:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(hq:0≤q){ω:ℂ}(hω:0<ω.im):
    (-Complex.I*ω)*laplace (causalPrimitive s f c q) (-Complex.I*ω)=lorentzResponse s f c q ω := by
  let g:=causalPrimitive s f c q
  let F:=fun z:ℂ=>z*laplace g z
  let G:=fun z:ℂ=>lorentzResponse s f c q (z*Complex.I)
  have hcG:=causal_continuous hs ht hf hc hq
  have hb(t:ℝ):‖g t‖≤2*(1/(f+c*q^s)):=by
    have H:=causal_bounded hs ht hf hc hq t;rw[Real.norm_of_nonneg H.1];exact H.2
  have hA:AnalyticOnNhd ℂ F {z:ℂ|0<z.re}:=fun z hz=>analyticAt_id.mul (laplace_analytic hcG hb hz)
  have hB:AnalyticOnNhd ℂ G {z:ℂ|0<z.re}:=by
    intro z hz
    have hw:0<(z*Complex.I).im:=by rw[Complex.mul_I_im];exact hz
    have hmap:AnalyticAt ℂ (fun w:ℂ=>w*Complex.I) z:=analyticAt_id.mul analyticAt_const
    exact (retarded_analytic hs ht hf hc hq hw).comp (f:=fun w:ℂ=>w*Complex.I) hmap
  have he(r:ℝ)(hr:0<r):F (r:ℂ)=G (r:ℂ):=by
    have hreal:laplace g (r:ℂ)=((∫t in Ioi (0:ℝ),exp (-r*t)*g t:ℝ):ℂ) := by
      unfold laplace;rw[←integral_complex_ofReal];apply integral_congr_ae;filter_upwards with t;push_cast;rfl
    unfold F G;rw[hreal,Wick_axis _ _ _ _ _ (add_nonneg hq (sq_nonneg r))]
    change (r:ℂ)*((∫t in Ioi (0:ℝ),exp (-r*t)*causalPrimitive s f c q t:ℝ):ℂ)=_
    rw[(causal_Laplace hs ht hf hc hq hr).2,←Complex.ofReal_mul];congr 1;field_simp
  have hw:0<(-Complex.I*ω).re:=by simpa[Complex.mul_re] using hω
  have H:=right_identity F G hA hB he hw
  change _=lorentzResponse s f c q ((-Complex.I*ω)*Complex.I) at H
  rw[show (-Complex.I*ω)*Complex.I=ω by ring_nf;rw[Complex.I_sq];ring] at H;exact H

#print axioms retarded_transform
end
end AdS4CFT3.Scalar.RobinSpectral
