import AdS4CFT3.MellinProtectedScalarBarnesMoments
import AdS4CFT3.MellinProtectedCollinearDbar
/-!
# Angular Barnes inversion on every simple or resonant integer radial shell

The packet at x=n>0 is Γ(y)²Γ(n−y)². It is inverted at every real
V>0, not just at V=1 or at the first few Taylor coefficients.
The answer is Γ(n)² times the standard Euler integral of
₂F₁(n,n;2n;1−V), with normalization Γ(n)^4/Γ(2n) at V=1.
-/
namespace AdS4CFT3.MellinProtectedIntegerAngularLines
open Real MeasureTheory Set FourierTransform
open scoped FourierTransform
open MellinContactPhysicalBetaProfile (h hc)
open MellinContactSphereBetaTriangle (pair ft_cont)
open MellinContactDoubleFourier (phase)
noncomputable section
abbrev P:=MellinContactSphereActualBarnes.actual
def half (n:ℕ):ℝ:=(n:ℝ)/2
def integral (n:ℕ) (v:ℝ):ℂ:=((1/sqrt v)^n:ℝ)*
    (∫ξ,phase ξ (-log v)*(pair (half n) (half n) ξ)^2)
def Euler (k:ℕ) (v:ℝ):ℝ:=∫u in (0:ℝ)..1,(u*(1-u))^k/(v+(1-v)*u)^(k+1)

theorem raised (n:ℕ) (t:ℝ):h (half n) (half n) t=h (1/2) (1/2) t^n:=by
  unfold h half
  rw [mul_pow,←rpow_mul_natCast (sigmoid_pos _).le,
    ←rpow_mul_natCast (sub_pos.mpr (sigmoid_lt_one _)).le]
  ring_nf

theorem opened {n:ℕ} (p:0<n) (v:ℝ):
    (∫ξ,phase ξ (-log v)*(pair (half n) (half n) ξ)^2)=
      ((Gamma (n:ℝ))^2:ℝ)*(∫t,hc (half n) (half n) t*hc (half n) (half n) (t-log v)):=by
  have N:0<half n:=by unfold half;positivity
  let f:=P.h (half n) (half n)
  have K:=MellinContactDoubleFourier.translated f (𝓕 f) (P.cont _ _) (ft_cont _ (P.integ N N))
    (P.integ N N) (P.freqInt N N) (-log v)
  have T (z:ℝ):𝓕 (𝓕 f) z=f z:=P.twice N N z
  simp_rw [T,←sq] at K
  have F (z:ℝ):pair (half n) (half n) z=(Gamma (n:ℝ):ℂ)*𝓕 f z:=by
    rw [P.vertical_pair N N,show half n+half n=(n:ℝ) by unfold half;ring]
  simp_rw [F,mul_pow,show ∀z:ℝ,phase z (-log v)*((Gamma (n:ℝ):ℂ)^2*(𝓕 f z)^2)=
    (Gamma (n:ℝ):ℂ)^2*(phase z (-log v)*(𝓕 f z)^2) by intro;ring]
  rw [integral_const_mul,←K];push_cast;rfl

theorem logit_power {v:ℝ} (hv:0<v) (k:ℕ) (t:ℝ):
    (1/sqrt v)^(k+1)*(h (half (k+1)) (half (k+1)) t*h (half (k+1)) (half (k+1)) (t-log v))=
      (sigmoid t*(1-sigmoid t))*((sigmoid t*(1-sigmoid t))^k/(v+(1-v)*sigmoid t)^(k+1)):=by
  rw [raised,raised,←mul_pow,←mul_pow]
  rw [show (1/sqrt v)*(h (1/2) (1/2) t*h (1/2) (1/2) (t-log v))=
    (sigmoid t*(1-sigmoid t))/(v+(1-v)*sigmoid t) by
      linear_combination MellinProtectedCollinearDbar.half_product hv t]
  rw [div_pow,pow_succ (sigmoid t*(1-sigmoid t))];ring

theorem measured {v:ℝ} (hv:0<v) (k:ℕ):
    integral (k+1) v=((Gamma (k+1))^2*Euler k v:ℝ):=by
  let F:=fun u:ℝ=>(u*(1-u))^k/(v+(1-v)*u)^(k+1)
  have E:=integral_image_eq_integral_deriv_smul_of_monotoneOn (s:=univ)
    MeasurableSet.univ (fun x _=>(hasDerivAt_sigmoid x).hasDerivWithinAt)
    (sigmoid_strictMono.monotone.monotoneOn univ) F
  rw [image_univ,range_sigmoid,setIntegral_univ,←integral_Ioc_eq_integral_Ioo,
    ←intervalIntegral.integral_of_le zero_le_one] at E
  have Q:(((1/sqrt v)^(k+1):ℝ):ℂ)*
      (∫t,hc (half (k+1)) (half (k+1)) t*hc (half (k+1)) (half (k+1)) (t-log v))=(Euler k v:ℂ):=by
    rw [Euler,E,←integral_complex_ofReal,←integral_const_mul]
    apply integral_congr_ae (.of_forall ?_);intro t
    unfold hc F;rw [smul_eq_mul];exact_mod_cast logit_power hv k t
  rw [integral,opened (by omega)]
  change ((1/sqrt v)^(k+1):ℝ)*(_*_)=_
  push_cast at Q ⊢
  linear_combination (Gamma ((k:ℝ)+1):ℂ)^2*Q

theorem forward {n:ℕ} (h:0<n):integral n 1=((Gamma n)^4/Gamma (2*n):ℝ):=by
  have N:0<half n:=by unfold half;positivity
  unfold integral
  simp only [sqrt_one,div_one,one_pow,Complex.ofReal_one,one_mul,log_one,neg_zero,phase,mul_zero,
    Complex.ofReal_zero,zero_mul,Complex.exp_zero]
  simp_rw [sq]
  rw [MellinProtectedScalarBarnesMoments.four N N N N,show half n+half n=(n:ℝ) by unfold half;ring,
    show (n:ℝ)+n=2*n by ring]
  push_cast;ring
#print axioms measured
#print axioms forward
end
end AdS4CFT3.MellinProtectedIntegerAngularLines
