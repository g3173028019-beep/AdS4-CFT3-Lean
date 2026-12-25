import AdS4CFT3.ThermalFrobenius
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Complex Euler weights on a real positive ray, with the exact Jacobian
to Mathlib's beta integral. Both convergence and the integral are established. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

@[simp] theorem posPower_ne (p:ℂ)(x:ℝ):posPower p x≠0:=Complex.exp_ne_zero _
@[simp] theorem posPower_add (p q:ℂ)(x:ℝ):posPower (p+q) x=posPower p x*posPower q x:=by unfold posPower;rw[←Complex.exp_add];congr 1;ring
@[simp] theorem posPower_neg (p:ℂ)(x:ℝ):posPower (-p) x=(posPower p x)⁻¹:=by unfold posPower;rw[neg_mul,Complex.exp_neg]
@[simp] theorem posPower_0 (x:ℝ):posPower 0 x=1:=by simp[posPower]
@[simp] theorem posPower_at_one (p:ℂ):posPower p 1=1:=by simp[posPower]
theorem posPower_one {x:ℝ}(hx:0<x):posPower 1 x=(x:ℂ):=by simp[posPower,←Complex.ofReal_exp,Real.exp_log hx]
theorem posPower_real (p:ℝ){x:ℝ}(hx:0<x):posPower (p:ℂ) x=((x^p:ℝ):ℂ):=by rw[posPower,Real.rpow_def_of_pos hx,Complex.ofReal_exp];push_cast;rw[mul_comm]
theorem posPower_mul (p:ℂ){x y:ℝ}(hx:0<x)(hy:0<y):posPower p (x*y)=posPower p x*posPower p y:=by
  unfold posPower;rw[Real.log_mul hx.ne' hy.ne',←Complex.exp_add];push_cast;congr 1;ring
theorem posPower_quot (p:ℂ){x y:ℝ}(hx:0<x)(hy:0<y):posPower p (x/y)=posPower p x*posPower (-p) y:=by
  unfold posPower;rw[Real.log_div hx.ne' hy.ne',←Complex.exp_add];push_cast;congr 1;ring
theorem posPower_norm (p:ℂ){x:ℝ}(hx:0<x):‖posPower p x‖=x^p.re:=by
  rw[posPower,Complex.norm_exp,Real.rpow_def_of_pos hx];simp only[Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero];rw[mul_comm]
theorem posPower_cpow (p:ℂ){x:ℝ}(hx:0<x):posPower p x=(x:ℂ)^p:=by
  rw[Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),←Complex.ofReal_log hx.le,posPower];rw[mul_comm]
theorem posPower_meas (p:ℂ):Measurable (posPower p):=by unfold posPower;fun_prop

def betaRay (A B:ℂ)(w:ℝ):ℂ:=posPower (A-1) w*posPower (-(A+B)) (1+w)

private def odds (x:ℝ):ℝ:=x/(1-x)
private theorem odds_deriv {x:ℝ}(hx:x∈Ioo 0 1):HasDerivAt odds (1/(1-x)^2) x:=by
  have E:HasDerivAt (fun t:ℝ=>1-t) (-1) x:=by convert (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x) using 1 <;> first | rfl | norm_num
  apply ((hasDerivAt_id x).div E (sub_pos.mpr hx.2).ne').congr_deriv;simp only[id_eq];ring
private theorem odds_image:odds '' Ioo (0:ℝ) 1=Ioi 0:=by
  ext w;constructor
  · rintro ⟨x,hx,rfl⟩;exact div_pos hx.1 (sub_pos.mpr hx.2)
  · intro hw;have P:0<w:=hw;have Q:0<1+w:=by linarith
    refine ⟨w/(1+w),⟨div_pos P Q,(div_lt_one Q).mpr (by linarith)⟩,?_⟩
    unfold odds;rw[show 1-w/(1+w)=1/(1+w) by field_simp[Q.ne'];ring];field_simp[Q.ne']
private theorem odds_inj:InjOn odds (Ioo (0:ℝ) 1):=by
  intro x hx y hy H;unfold odds at H;have E:=(div_eq_div_iff (sub_pos.mpr hx.2).ne' (sub_pos.mpr hy.2).ne').mp H;nlinarith

private theorem betaJac (A B:ℂ){x:ℝ}(hx:x∈Ioo 0 1):
    |1/(1-x)^2| • betaRay A B (odds x)=(x:ℂ)^(A-1)*(1-(x:ℂ))^(B-1):=by
  have Y:0<1-x:=sub_pos.mpr hx.2
  have J:((1/(1-x)^2:ℝ):ℂ)=posPower (-2) (1-x):=by
    rw[posPower_neg,show (2:ℂ)=1+1 by norm_num,posPower_add,posPower_one Y];push_cast;ring
  have W:1+odds x=1/(1-x):=by unfold odds;field_simp[Y.ne'];ring
  rw[abs_of_pos (by positivity : 0<1/(1-x)^2),Complex.real_smul,J,betaRay,W,odds,posPower_quot _ hx.1 Y,posPower_quot _ zero_lt_one Y,posPower_at_one,one_mul,neg_neg,←posPower_cpow (A-1) hx.1,show 1-(x:ℂ)=((1-x:ℝ):ℂ) by push_cast;rfl,←posPower_cpow (B-1) Y]
  calc
    _=posPower (A-1) x*(posPower (-2) (1-x)*posPower (-(A-1)) (1-x)*posPower (A+B) (1-x)):=by ring
    _=_:=by rw[←posPower_add,←posPower_add];congr 2;ring

theorem betaRay_integrable {A B:ℂ}(hA:0<A.re)(hB:0<B.re):IntegrableOn (betaRay A B) (Ioi 0):=by
  have J:=integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo (fun x hx=>(odds_deriv hx).hasDerivWithinAt) odds_inj (g:=betaRay A B)
  rw[odds_image] at J;apply J.mpr
  have H:=Complex.betaIntegral_convergent hA hB
  rw[intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,integrableOn_Ioc_iff_integrableOn_Ioo] at H
  exact H.congr_fun (fun x hx=>(betaJac A B hx).symm) measurableSet_Ioo

theorem betaRay_value (A B:ℂ):(∫w in Ioi (0:ℝ),betaRay A B w)=Complex.betaIntegral A B:=by
  have J:=integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo (fun x hx=>(odds_deriv hx).hasDerivWithinAt) odds_inj (betaRay A B)
  rw[odds_image] at J
  rw[J,Complex.betaIntegral,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo];apply setIntegral_congr_fun measurableSet_Ioo;intro x hx;exact betaJac A B hx

#print axioms betaRay_integrable
#print axioms betaRay_value
end
end AdS4CFT3.Scalar.Thermal
