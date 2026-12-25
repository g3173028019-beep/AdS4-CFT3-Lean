import AdS4CFT3.ThermalKMS

/-! Causal chiral transform. For complex frequency in the upper half-plane,
these are actual Laplace integrals over a positive null ray, not boundary
values reconstructed from a spectral density. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology Interval
noncomputable section

def retArg (m:ℝ)(k:ℂ):ℂ:=(m:ℂ)/2-I*k
def causalWave (m:ℝ)(k:ℂ)(u:ℝ):ℂ:=Complex.exp (-(retArg m k)*(u:ℂ))*Complex.ofReal ((1-Real.exp (-u))^(-m))
def causalLine (m:ℝ)(k:ℂ):ℝ→ℂ:=(Ioi (0:ℝ)).indicator (causalWave m k)
lemma retArg_re (m:ℝ)(k:ℂ):(retArg m k).re=m/2+k.im:=by simp [retArg,Complex.mul_re]
lemma causal_meas (m:ℝ)(k:ℂ):Measurable (causalLine m k):=by unfold causalLine causalWave;apply Measurable.indicator _ measurableSet_Ioi;fun_prop
def twoSinh (u:ℝ):ℝ:=2*Real.sinh (u/2)
lemma twoSinh_pos {u:ℝ}(hu:0<u):0<twoSinh u:=mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (by linarith))
lemma twoSinh_exp (u:ℝ):twoSinh u=Real.exp (u/2)*(1-Real.exp (-u)):=by
  unfold twoSinh;rw[Real.sinh_eq,mul_sub,mul_one,←Real.exp_add];rw[show u/2+-u=-(u/2) by ring];ring
lemma causal_on {u:ℝ}(hu:0<u)(m:ℝ)(k:ℂ):
    causalLine m k u=Complex.exp (I*k*(u:ℂ))*Complex.ofReal ((twoSinh u)^(-m)):=by
  have h:0<1-Real.exp (-u):=sub_pos.mpr (by exact (Real.exp_lt_one_iff.mpr (by linarith)))
  rw[causalLine,indicator_of_mem hu,causalWave,twoSinh_exp,Real.mul_rpow (Real.exp_pos _).le h.le,←Real.exp_mul,Complex.ofReal_mul,←mul_assoc,Complex.ofReal_exp,←Complex.exp_add];congr 2;unfold retArg;push_cast;ring

private def rayCoord (x:ℝ):ℝ:=-Real.log x
private lemma rayDeriv {x:ℝ}(hx:x∈Ioo 0 1):HasDerivAt rayCoord (-x⁻¹) x:=(Real.hasDerivAt_log hx.1.ne').neg
private lemma rayInj :InjOn rayCoord (Ioo 0 1):=by intro a ha b hb E;unfold rayCoord at E;exact Real.log_injOn_pos ha.1 hb.1 (neg_inj.mp E)
private lemma rayImage :rayCoord '' Ioo 0 1=Ioi 0:=by
  ext u;constructor
  · rintro ⟨x,hx,rfl⟩;exact neg_pos.mpr (Real.log_neg hx.1 hx.2)
  · intro hu;refine ⟨Real.exp (-u),⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)⟩,?_⟩;simp[rayCoord]
private lemma rayJac (m:ℝ)(k:ℂ){x:ℝ}(hx:x∈Ioo 0 1):
    |-(x⁻¹)| • causalWave m k (rayCoord x)=(x:ℂ)^(retArg m k-1)*(1-(x:ℂ))^((1-(m:ℂ))-1):=by
  have H:0<1-x:=sub_pos.mpr hx.2
  rw[abs_neg,abs_of_pos (inv_pos.mpr hx.1),Complex.real_smul,causalWave,rayCoord,neg_neg,Real.exp_log hx.1]
  have E:Complex.exp (-(retArg m k)*((-Real.log x:ℝ):ℂ))=posPower (retArg m k) x:=by unfold posPower;push_cast;ring_nf
  rw[E,←posPower_cpow _ hx.1,show 1-(x:ℂ)=((1-x:ℝ):ℂ) by push_cast;rfl,←posPower_cpow _ H,show 1-(m:ℂ)-1=((-m:ℝ):ℂ) by push_cast;ring,posPower_real _ H,sub_eq_add_neg (retArg m k) 1,posPower_add,posPower_neg,posPower_one hx.1];push_cast;ring

theorem causal_line_integrable {m:ℝ}{k:ℂ}(h:0<(retArg m k).re)(h1:m<1):Integrable (causalLine m k):=by
  rw[causalLine,integrable_indicator_iff measurableSet_Ioi]
  have J:=integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo (fun x hx=>(rayDeriv hx).hasDerivWithinAt) rayInj (g:=causalWave m k)
  rw[rayImage] at J;apply J.mpr
  have H:=Complex.betaIntegral_convergent h (by simpa using sub_pos.mpr h1 : 0<(1-(m:ℂ)).re)
  rw[intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,integrableOn_Ioc_iff_integrableOn_Ioo] at H
  exact H.congr_fun (fun x hx=>(rayJac m k hx).symm) measurableSet_Ioo

/-- Full complex Fourier–Laplace transform of θ(u)(2 sinh(u/2))^(−m).
In the convergence range no distributions at u=0 are required. -/
theorem causal_line_transform {m:ℝ}{k:ℂ}(h:0<(retArg m k).re)(h1:m<1):
    (∫u:ℝ,causalLine m k u)=Complex.Gamma (retArg m k)*Complex.Gamma (1-(m:ℂ))/Complex.Gamma (retArg m k+(1-(m:ℂ))):=by
  rw[causalLine,integral_indicator measurableSet_Ioi]
  have J:=integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo (fun x hx=>(rayDeriv hx).hasDerivWithinAt) rayInj (causalWave m k)
  rw[rayImage] at J
  rw[J,←Complex.betaIntegral_eq_Gamma_mul_div _ _ h (by simpa using sub_pos.mpr h1 : 0<(1-(m:ℂ)).re),Complex.betaIntegral,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo;intro x hx;exact rayJac m k hx

#print axioms causal_line_transform
end
end AdS4CFT3.Scalar.Thermal
