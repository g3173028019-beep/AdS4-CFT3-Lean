import AdS4CFT3.MixedLDPLaw
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! # Universal one-particle edge and the disappearing short-range core
Use the exact scale x=2T y, w=1−1/T. The limiting y-law has unit
exponential density on the positive half-line. -/
noncomputable section
namespace AdS4CFT3.MassGas.Edge
open AdS4CFT3.MassGas Oscillatory QuantumGas MeasureTheory Real Set Filter
open scoped Topology
def soft (T y:ℝ):=exp (-y)/(1+exp (-2*T*y))
def expo (y:ℝ):=(Ioi (0:ℝ)).indicator (fun t=>exp (-t)) y
def env (y:ℝ):=exp (-|y|)
lemma soft_eq {T:ℝ} (hT:T≠0) (y:ℝ):
    exp ((1-1/T)*(2*T*y)/2)*boltz (2*T*y)=soft T y:=by
  have h₁:(1-1/T)*(2*T*y)/2=T*y-y:=by field_simp <;> ring
  have h₂: -2*T*y= -(T*y)-(T*y):=by ring
  rw [h₁,soft,boltz,show 2*T*y/2=T*y by ring,cosh_eq,h₂,exp_sub,exp_sub,exp_neg,exp_neg]
  field_simp [(exp_pos _).ne'] <;> ring
lemma soft_bounds {T:ℝ} (hT:1≤T) (y:ℝ):0≤soft T y ∧ soft T y≤env y:=by
  constructor
  · unfold soft;positivity
  · unfold soft env;rcases le_total 0 y with hy|hy
    · rw [abs_of_nonneg hy];exact div_le_self (exp_pos _).le (by linarith [exp_pos (-2*T*y)])
    · rw [abs_of_nonpos hy,neg_neg];apply (div_le_iff₀ (by positivity)).mpr
      have hh: -y≤y+(-2*T*y):=by nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hT) hy]
      have H:=exp_le_exp.mpr hh;rw [exp_add] at H
      linarith only [H,exp_pos y]
lemma soft_limit {y:ℝ} (hy:y≠0):Tendsto (fun T=>soft T y) atTop (𝓝 (expo y)):=by
  rcases lt_or_gt_of_ne hy with h|h
  · have hi:Tendsto (fun T:ℝ=>exp (-2*T*y)) atTop atTop:=by
      convert tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (show 0< -2*y by linarith)) using 1
      funext T;congr 1;change -2*T*y=(-2*y)*T;ring
    have hu:Tendsto (fun T:ℝ=>1+exp (-2*T*y)) atTop atTop:=tendsto_atTop_add_const_left _ _ hi
    simpa only [soft,expo,indicator_of_notMem (show y∉Ioi 0 from not_lt.mpr h.le) _] using (tendsto_const_nhds (x:=exp (-y))).div_atTop hu
  · have hi:Tendsto (fun T:ℝ=>exp (-2*T*y)) atTop (𝓝 0):=by
      convert tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (show -2*y<0 by linarith)) using 1
      funext T;congr 1;change -2*T*y=(-2*y)*T;ring
    have H:=(tendsto_const_nhds (x:=exp (-y))).div (tendsto_const_nhds (x:=(1:ℝ))|>.add hi) (by norm_num)
    rw [show expo y=exp (-y) from indicator_of_mem (show y∈Ioi 0 from h) _]
    simp only [add_zero,div_one] at H;apply H.congr;intro T;rfl
lemma env_int:Integrable env:=by
  have h:Integrable (fun y:ℝ=>2*boltz (2*y)):=((integrable_comp_mul_left_iff boltz (R:=2) (by norm_num)).mpr boltz_integrable).const_mul 2
  apply h.mono' (show Continuous env by unfold env;fun_prop).aestronglyMeasurable
  apply Filter.Eventually.of_forall;intro y;unfold env;rw [Real.norm_of_nonneg (exp_pos _).le]
  have H:=(boltz_sandwich (2*y)).2
  rwa [abs_mul,abs_of_pos (by norm_num:0<(2:ℝ)),show -(2*|y|)/2= -|y| by ring] at H
lemma expo_int:Integrable expo:=(integrableOn_exp_neg_Ioi 0).integrable_indicator measurableSet_Ioi
lemma expo_mass:(∫y,expo y)=1:=by unfold expo;rw [integral_indicator measurableSet_Ioi];exact integral_exp_neg_Ioi_zero
def core (a s:ℝ):=1-cosh a^2/(cosh s^2+sinh a^2)
lemma core_bounds (a s:ℝ):0≤core a s ∧ core a s≤1:=by
  have hd:0<cosh s^2+sinh a^2:=by positivity
  unfold core;constructor
  · apply sub_nonneg.mpr;rw [div_le_one hd]
    nlinarith only [cosh_sq_sub_sinh_sq a,cosh_sq_sub_sinh_sq s,sq_nonneg (sinh s)]
  · exact sub_le_self _ (div_nonneg (sq_nonneg _) hd.le)
lemma core_identity (a s:ℝ):
    tanh s^2*(1+sinh a^2*(cosh s^2)⁻¹)⁻¹=core a s:=by
  have hd:0<cosh s^2+sinh a^2:=by positivity
  have hD:0<1+sinh a^2*(cosh s^2)⁻¹:=by positivity
  rw [tanh_eq_sinh_div_cosh,core]
  field_simp [(cosh_pos _).ne',hd.ne',hD.ne'] <;>
    nlinarith only [cosh_sq_sub_sinh_sq a,cosh_sq_sub_sinh_sq s]
lemma core_limit (a:ℝ) {u:ℝ} (hu:u≠0):Tendsto (fun T:ℝ=>core a (T*u)) atTop (𝓝 1):=by
  have hc:Tendsto (fun t:ℝ=>cosh t) atTop atTop:=by
    apply tendsto_atTop_mono' _ (f₁:=fun t:ℝ=>(1/2)*exp t) _ (tendsto_exp_atTop.const_mul_atTop (by norm_num))
    exact .of_forall fun t=>by change (1/2)*exp t≤cosh t;rw [cosh_eq];linarith [exp_pos (-t)]
  have hU:0 < |u|:=abs_pos.mpr hu
  have H:Tendsto (fun T:ℝ=>cosh (T*u)) atTop atTop:=by
    apply (hc.comp (tendsto_id.const_mul_atTop hU)).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
    change cosh (|u| * T)=cosh (T*u)
    rw [←cosh_abs (x:=T*u),abs_mul,abs_of_nonneg hT,mul_comm]
  have hh:Tendsto (fun T:ℝ=>cosh (T*u)^2+sinh a^2) atTop atTop:=
    tendsto_atTop_add_const_right _ _ ((tendsto_pow_atTop (by decide:2≠0)).comp H)
  have hd:=(tendsto_const_nhds (x:=cosh a^2)).div_atTop hh
  simpa only [core,sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))|>.sub hd)
end AdS4CFT3.MassGas.Edge
