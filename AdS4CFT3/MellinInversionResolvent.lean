import AdS4CFT3.MellinInversionZeta
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-! # Elementary integrals of the Lorentzian Stieltjes resolvents
Endpoint and absolute-convergence conditions are checked, including the
arctangent angular representation and the subtracted pure resolvent. -/
namespace AdS4CFT3.MellinInversionResolvent
open Real MeasureTheory Filter Set MellinInversionZeta
open scoped Topology
noncomputable section
def nu:=volume.restrict (Ioi (0:ℝ))
def f (t b x:ℝ):=1/((x+t)*(1+b*x))
def F (t b x:ℝ):=(log (x+t)-log (1+b*x))/(1-t*b)
theorem derivF {t b:ℝ}(ht:0<t)(hb:0<b)(htb:t*b<1){x:ℝ}(hx:0≤x):HasDerivAt (F t b) (f t b x) x:=by
  have d:=((((hasDerivAt_id x).add_const t).log (by change x+t≠0;positivity)).sub (((hasDerivAt_const x 1).add ((hasDerivAt_id x).const_mul b)).log (by change 1+b*x≠0;positivity))).div_const (1-t*b)
  convert! d using 1;unfold f;simp only [Pi.add_apply,id_eq];field_simp [show 1-t*b≠0 by linarith] <;>ring
theorem limitF {t b:ℝ}(ht:0<t)(hb:0<b):
    Tendsto (F t b) atTop (𝓝 ((-log b)/(1-t*b))):=by
  have H:=((tendsto_const_nhds (x:=(1:ℝ))).add ((tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul t)).div
    ((tendsto_inv_atTop_zero (𝕜:=ℝ)).add_const b) (by simpa using hb.ne')
  simp only [mul_zero,add_zero,zero_add] at H
  have q:1/b≠0:=by positivity
  have E:=((continuousAt_log q).tendsto.comp H).div_const (1-t*b)
  rw [one_div,log_inv] at E
  apply E.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  unfold F;change log ((1+t*x⁻¹)/(x⁻¹+b))/(1-t*b)=_
  rw [show (1+t*x⁻¹)/(x⁻¹+b)=(x+t)/(1+b*x) by field_simp [hx.ne',show x⁻¹+b≠0 by positivity] <;>ring,
    log_div (by positivity) (by positivity)]
theorem integral {t b:ℝ}(ht:0<t)(hb:0<b)(htb:t*b<1):
    ∫x,f t b x ∂nu=(-log t-log b)/(1-t*b):=by
  have e:=integral_Ioi_of_hasDerivAt_of_nonneg (derivF ht hb htb (x:=0) le_rfl).continuousAt.continuousWithinAt
    (fun x (hx:x∈Ioi (0:ℝ))=>derivF ht hb htb hx.le) (fun x (hx:x∈Ioi (0:ℝ))=>by have hh:0<x:=hx;unfold f;positivity) (limitF ht hb)
  rw [show (∫x,f t b x ∂nu)=_ from e];unfold F;simp;ring
theorem int_f {t b:ℝ}(ht:0<t)(hb:0<b)(htb:t*b<1):Integrable (f t b) nu:=
  integrableOn_Ioi_deriv_of_nonneg (derivF ht hb htb (x:=0) le_rfl).continuousAt.continuousWithinAt
    (fun x (hx:x∈Ioi (0:ℝ))=>derivF ht hb htb hx.le) (fun x (hx:x∈Ioi (0:ℝ))=>by have hh:0<x:=hx;unfold f;positivity) (limitF ht hb)
theorem theta {x:ℝ}(hx:0<x):∫y,1/(1+x*y^2) ∂mu=arctan (sqrt x)/sqrt x:=by
  have hs:=sqrt_pos.mpr hx
  have d (y:ℝ):HasDerivAt (fun y=>arctan (sqrt x*y)/sqrt x) (1/(1+x*y^2)) y:=by
    have e:=(((hasDerivAt_arctan (sqrt x*y)).comp y ((hasDerivAt_id y).const_mul (sqrt x))).div_const (sqrt x))
    convert! e using 1;rw [mul_pow,sq_sqrt hx.le];field_simp [hs.ne'] <;>ring
  have c:Continuous (fun y:ℝ=>1/(1+x*y^2)):=by fun_prop (disch:=intro y;positivity)
  unfold mu I;rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _=>d y) (c.intervalIntegrable ..)]
  simp
theorem sub_res {t:ℝ}(ht:t∈I):
    ∫x,((x+t)⁻¹-(x+1)⁻¹) ∂nu= -log t:=by
  have e: (fun x:ℝ=>(x+t)⁻¹-(x+1)⁻¹)=ᵐ[nu] fun x=>(1-t)*f t 1 x:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have a:0<x:=hx;have b:0<t:=ht.1;unfold f;field_simp <;>ring
  rw [integral_congr_ae e,integral_const_mul,integral ht.1 zero_lt_one (by simpa using ht.2),log_one]
  field_simp [sub_ne_zero.mpr ht.2.ne'] <;>ring
#print axioms integral
#print axioms theta
end
end AdS4CFT3.MellinInversionResolvent
