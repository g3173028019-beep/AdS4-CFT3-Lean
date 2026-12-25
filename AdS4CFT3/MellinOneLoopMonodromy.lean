import AdS4CFT3.MellinLongSpectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-! # The one-loop double discontinuity from genuine coupling derivatives
For an analytic spectral term (a+b g+c g²) exp[(γ g+η g²) L/2],
the second Taylor coefficient is quadratic in L. Its double discontinuity
along L→L±2πi keeps only (a γ²/8) L². The terms with the unknown one-loop
dimension and OPE correction drop out. Here g=1/(π² cT) when paired with
the formally established scaled gravitational shifts. -/
namespace AdS4CFT3.MellinOneLoopMonodromy
open Real Complex
noncomputable section
def P (a b c x:ℂ):=a+b*x+c*x^2
def P' (b c x:ℂ):=b+2*c*x
theorem derivP (a b c x:ℂ):HasDerivAt (P a b c) (P' b c x) x:=by
  have h:=((hasDerivAt_const x a).add ((hasDerivAt_id x).const_mul b)).add ((hasDerivAt_pow 2 x).const_mul c)
  convert! h using 1 <;>simp [P,P'] <;>ring
theorem derivP' (b c x:ℂ):HasDerivAt (P' b c) (2*c) x:=by
  convert! (hasDerivAt_const x b).add ((hasDerivAt_id x).const_mul (2*c)) using 1 <;>simp [P']
def E (γ η L x:ℂ):=Complex.exp (P 0 γ η x*L/2)
theorem derivE (γ η L x:ℂ):HasDerivAt (E γ η L) (P' γ η x*L/2*E γ η L x) x:=by
  have h:=(((derivP 0 γ η x).mul_const L).div_const 2).cexp
  convert! h using 1 <;>unfold E <;>ring
def response (a b c γ η L x:ℂ):=P a b c x*E γ η L x
def pref (a b c γ η L x:ℂ):=P' b c x+P a b c x*(P' γ η x*L/2)
theorem first (a b c γ η L x:ℂ):HasDerivAt (response a b c γ η L)
    (pref a b c γ η L x*E γ η L x) x:=by
  have h:=(derivP a b c x).mul (derivE γ η L x)
  convert! h using 1 <;>unfold pref <;>ring
def jet (a b c γ η L:ℂ):=iteratedDeriv 2 (response a b c γ η L) 0/2
theorem quadratic (a b c γ η L:ℂ):jet a b c γ η L=c+(b*γ+a*η)*L/2+a*γ^2*L^2/8:=by
  have fd:deriv (response a b c γ η L)=fun x=>pref a b c γ η L x*E γ η L x:=
    funext (fun x=>(first a b c γ η L x).deriv)
  have h:=((derivP' b c 0).add ((derivP a b c 0).mul (((derivP' γ η 0).mul_const L).div_const 2))).mul (derivE γ η L 0)
  rw [jet,iteratedDeriv_succ,iteratedDeriv_one,fd]
  have eq:deriv (fun x=>pref a b c γ η L x*E γ η L x) 0= _:=h.deriv
  rw [eq];simp [E,P,P',pref];ring

def dd (f:ℂ→ℂ)(L:ℂ):=f L-(f (L+2*(π:ℂ)*I)+f (L-2*(π:ℂ)*I))/2
theorem only_log_squared (a b c γ η L:ℂ):
    dd (jet a b c γ η) L=(π:ℂ)^2*a*γ^2/2:=by
  simp only [dd,quadratic];ring_nf;rw [I_sq];ring
def level (n:ℕ)(L:ℂ):=Complex.exp ((n:ℂ)*L)
theorem periodic (n:ℕ)(L:ℂ):level n (L+2*(π:ℂ)*I)=level n L ∧ level n (L-2*(π:ℂ)*I)=level n L:=by
  simp only [level,mul_add,mul_sub,Complex.exp_add,Complex.exp_sub,Complex.exp_natCast_mul,Complex.exp_two_pi_mul_I,one_pow,mul_one,div_one] <;>trivial
theorem actual (n:ℕ)(a b c γ η L:ℂ):
    dd (fun l=>level n l*jet a b c γ η l) L=level n L*((π:ℂ)^2*a*γ^2/2):=by
  rw [←only_log_squared a b c γ η L];simp only [dd,(periodic n L).1,(periodic n L).2];ring
#print axioms actual
end
end AdS4CFT3.MellinOneLoopMonodromy
