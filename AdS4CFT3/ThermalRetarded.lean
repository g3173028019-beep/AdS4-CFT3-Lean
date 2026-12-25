import AdS4CFT3.ThermalEquation
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! The retarded scalar response on R×H² in the upper frequency half-plane.
The same smooth, ingoing solution solves the hyperbolic-black-hole radial field
equation. The response/source gamma ratio follows from two separate beta
integrals; source-response normalization is explicitly stated. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set
open scoped Topology
noncomputable section

def aMode (s xi:ℝ)(omega:ℂ):ℂ:=gaussA omega (betaMinus s) xi
def bMode (s xi:ℝ)(omega:ℂ):ℂ:=gaussB omega (betaMinus s) xi
def stripped (p a b:ℂ)(s u:ℝ):ℂ:=posPower p (1-u)*eulerMode a b s u
def thermalField (s xi:ℝ)(omega:ℂ)(u:ℝ):ℂ:=radialWeight (horizonExp omega) (betaMinus s) u*eulerMode (aMode s xi omega) (bMode s xi omega) s u
def sourceDatum (a b:ℂ)(s:ℝ):ℂ:=Complex.betaIntegral (s:ℂ) b
def responseDatum (a b:ℂ)(s:ℝ):ℂ:= -a/(s:ℂ)*Complex.betaIntegral (a+(s:ℂ)) (1-(s:ℂ))
def green (s xi:ℝ)(omega:ℂ):ℂ:=Complex.Gamma (-(s:ℂ))/Complex.Gamma (s:ℂ)*
  (Complex.Gamma (aMode s xi omega+(s:ℂ))*Complex.Gamma (bMode s xi omega+(s:ℂ)))/
  (Complex.Gamma (aMode s xi omega)*Complex.Gamma (bMode s xi omega))

theorem upper_real_parts (s xi:ℝ)(omega:ℂ):
    (aMode s xi omega).re=(1-s+omega.im)/2 ∧ (bMode s xi omega).re=(1-s+omega.im)/2:=by
  unfold aMode bMode gaussA gaussB horizonExp betaMinus;constructor <;> simp[Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.div_re] <;> ring

private theorem powerAtBoundary (p:ℂ):Tendsto (fun u:ℝ=>posPower p (1-u)) (𝓝[>]0) (𝓝 1):=by
  have C:ContinuousAt (fun u:ℝ=>posPower p (1-u)) 0:=by apply ContinuousAt.comp_of_eq (f:=fun u:ℝ=>1-u) (g:=posPower p) (posPower_deriv p zero_lt_one).continuousAt (by fun_prop);simp
  simpa only[sub_zero,posPower_at_one] using C.continuousWithinAt.tendsto (s:=Ioi 0)

theorem stripped_traces (p:ℂ){a b:ℂ}{s:ℝ}(ha:0≤a.re)(hb:0<b.re)(hs:0<s)(hS:s<1):
    Tendsto (stripped p a b s) (𝓝[>]0) (𝓝 (sourceDatum a b s)) ∧
    Tendsto (fun u:ℝ=>((u^(1-s):ℝ):ℂ)*deriv (stripped p a b s) u) (𝓝[>]0) (𝓝 ((s:ℂ)*responseDatum a b s)):=by
  have W:=powerAtBoundary p
  have H:=euler_source ha hb hs
  have V:=euler_flux ha hb hs hS
  have X:ContinuousAt (fun u:ℝ=>((u^(1-s):ℝ):ℂ)) 0:=Complex.continuous_ofReal.continuousAt.comp (Real.continuous_rpow_const (sub_nonneg.mpr hS.le)).continuousAt
  have Z:Tendsto (fun u:ℝ=>((u^(1-s):ℝ):ℂ)) (𝓝[>]0) (𝓝 0):=by simpa only[Real.zero_rpow (sub_pos.mpr hS).ne',Complex.ofReal_zero] using X.continuousWithinAt.tendsto (s:=Ioi 0)
  have D:Tendsto (fun u:ℝ=>(1-(u:ℂ))) (𝓝[>]0) (𝓝 1):=by
    have F:ContinuousAt (fun u:ℝ=>(1-(u:ℂ))) 0:=by fun_prop
    simpa using F.continuousWithinAt.tendsto (s:=Ioi 0)
  have T:=(((W.const_mul (-p)).div D one_ne_zero).mul H)
  constructor
  · change Tendsto (fun u:ℝ=>posPower p (1-u)*eulerMode a b s u) _ _;simpa only[one_mul,sourceDatum] using W.mul H
  · have L:=(Z.mul T).add (W.mul V)
    have E:(s:ℂ)*responseDatum a b s=(-a)*Complex.betaIntegral (a+(s:ℂ)) (1-(s:ℂ)):=by unfold responseDatum;field_simp[Complex.ofReal_ne_zero.mpr hs.ne']
    rw[E];apply (show Tendsto _ (𝓝[>](0:ℝ)) (𝓝 ((-a)*Complex.betaIntegral (a+(s:ℂ)) (1-(s:ℂ)))) by simpa only[mul_one,div_one,zero_mul,one_mul,zero_add] using L).congr'
    filter_upwards[self_mem_nhdsWithin,nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0) (Iio_mem_nhds zero_lt_one)] with u hu hU
    have hp:0<u:=hu;have hP:0<1-u:=sub_pos.mpr hU
    have A:HasDerivAt (fun v:ℝ=>1-v) (-1) u:=by convert (hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u) using 1 <;> first | rfl | norm_num
    have P:=((posPower_deriv p hP).scomp u A)
    have M:HasDerivAt (eulerMode a b s) (deriv (eulerMode a b s) u) u:=(euler_jets ha hb hs hp).1.differentiableAt.hasDerivAt
    have F:=P.fun_mul M
    change _=((u^(1-s):ℝ):ℂ)*deriv (fun v=>posPower p (1-v)*eulerMode a b s v) u
    have Df:=F.deriv; dsimp only[Function.comp_apply] at Df; rw[Df,Complex.real_smul];dsimp only[Pi.div_apply];push_cast;ring

theorem beta_quotient {a b:ℂ}{s:ℝ}(ha:0<a.re)(hb:0<b.re)(hs:0<s)(hS:s<1):
    responseDatum a b s/sourceDatum a b s=Complex.Gamma (-(s:ℂ))/Complex.Gamma (s:ℂ)*(Complex.Gamma (a+(s:ℂ))*Complex.Gamma (b+(s:ℂ)))/(Complex.Gamma a*Complex.Gamma b):=by
  have A:0<(a+(s:ℂ)).re:=by simp;linarith
  have B:0<(1-(s:ℂ)).re:=by simpa using sub_pos.mpr hS
  have U:0<(b+(s:ℂ)).re:=by simp;linarith
  have N:(s:ℂ)≠0:=ofReal_ne_zero.mpr hs.ne'
  have aN:a≠0:=by intro h;rw[h] at ha;exact (lt_irrefl (0:ℝ)) ha
  have G:=Complex.Gamma_add_one (-(s:ℂ)) (neg_ne_zero.mpr N)
  rw[show -(s:ℂ)+1=1-(s:ℂ) by ring] at G
  rw[responseDatum,sourceDatum,Complex.betaIntegral_eq_Gamma_mul_div _ _ A B,Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa using hs) hb,show a+(s:ℂ)+(1-(s:ℂ))=a+1 by ring,Complex.Gamma_add_one a aN,G,add_comm (s:ℂ) b]
  field_simp[N,aN,Complex.Gamma_ne_zero_of_re_pos ha,Complex.Gamma_ne_zero_of_re_pos hb,Complex.Gamma_ne_zero_of_re_pos (show 0<(s:ℂ).re from hs),Complex.Gamma_ne_zero_of_re_pos U] <;> ring

theorem sourceDatum_ne {a b:ℂ}{s:ℝ}(hb:0<b.re)(hs:0<s):sourceDatum a b s≠0:=by
  rw[sourceDatum,Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa using hs) hb]
  exact div_ne_zero (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos hs) (Complex.Gamma_ne_zero_of_re_pos hb)) (Complex.Gamma_ne_zero_of_re_pos (by simp;linarith))

/-- Genuine horizon datum after removing the infalling power, with no
boundary-value relation assumed. It is nonzero throughout the retarded half-plane. -/
theorem incoming_horizon {a b:ℂ}{s:ℝ}(ha:0≤a.re)(hb:0<b.re)(hs:0<s)(p q:ℂ):
    Tendsto (fun u:ℝ=>radialWeight p q u*eulerMode a b s u/posPower p (1-u))
      (𝓝[<]1) (𝓝 (Complex.betaIntegral (a+(s:ℂ)) b)) ∧ Complex.betaIntegral (a+(s:ℂ)) b≠0:=by
  have A:0<(a+(s:ℂ)).re:=by simp;linarith
  have C:=((posPower_deriv q zero_lt_one).continuousAt.mul (euler_jets ha hb hs zero_lt_one).1.continuousAt).continuousWithinAt.tendsto (s:=Iio 1)
  change Tendsto (fun u:ℝ=>posPower q u*eulerMode a b s u) (𝓝[<]1) (𝓝 (posPower q 1*eulerMode a b s 1)) at C
  constructor
  · apply (show Tendsto (fun u:ℝ=>posPower q u*eulerMode a b s u) (𝓝[<]1) (𝓝 (Complex.betaIntegral (a+(s:ℂ)) b)) by simpa only[Pi.mul_apply,posPower_at_one,euler_horizon,one_mul] using C).congr'
    filter_upwards with u;unfold radialWeight;field_simp[posPower_ne p (1-u)]
  · rw[Complex.betaIntegral_eq_Gamma_mul_div _ _ A hb]
    exact div_ne_zero (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos A) (Complex.Gamma_ne_zero_of_re_pos hb)) (Complex.Gamma_ne_zero_of_re_pos (by rw[Complex.add_re];linarith))

theorem thermal_compact_solution {s xi:ℝ}{omega:ℂ}(hs:0<s)(hS:s<1)(hw:0<omega.im){u:ℝ}(hu:u∈Ioo 0 1):
    compactKG omega (thermalMass s) (angularSpec xi) (thermalField s xi omega) u=0:=by
  obtain ⟨A,B⟩:=upper_real_parts s xi omega
  have ha:0<(aMode s xi omega).re:=by rw[A];linarith
  have hb:0<(bMode s xi omega).re:=by rw[B];linarith
  have H:=compact_gauss omega s xi (eulerMode (aMode s xi omega) (bMode s xi omega) s) hu (fun v hv=>(euler_jets ha.le hb hs hv.1).1.differentiableAt) (euler_jets ha.le hb hs hu.1).2.differentiableAt
  unfold thermalField;rw[H];change _*forwardGauss (aMode s xi omega) (bMode s xi omega) (1-(s:ℂ)) _ u=0;rw[euler_gauss ha.le hb hs hu.1,mul_zero]

/-- Thermal retarded coefficient B/A in the convention φ∼A r^(−Δ−)+B r^(−Δ+).
A physical correlator may include action normalization (2ν) and finite contacts. -/
theorem upper_response_ratio {s xi:ℝ}{omega:ℂ}(hs:0<s)(hS:s<1)(hw:0<omega.im):
    responseDatum (aMode s xi omega) (bMode s xi omega) s/sourceDatum (aMode s xi omega) (bMode s xi omega) s=green s xi omega:=by
  obtain ⟨A,B⟩:=upper_real_parts s xi omega;apply beta_quotient _ _ hs hS
  · rw[A];linarith
  · rw[B];linarith

#print axioms thermal_compact_solution
#print axioms stripped_traces
#print axioms upper_response_ratio
end
end AdS4CFT3.Scalar.Thermal
