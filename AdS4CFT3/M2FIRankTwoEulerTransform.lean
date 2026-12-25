import AdS4CFT3.M2FIRankTwoLocalizedMultitrace
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Data.Nat.Choose.Central
/-! # Resummation of the actual real-FI gap moments
The central-binomial factor is the free axial oscillator. Its product
with the FI-dependent gap series transports the hypergeometric ODE
from parameters (1/2±iζ;3/2) to (1±iζ;3/2). We prove the
transformation in R[[X]], entirely by coefficients and Leibniz. No
analytic continuation, convergence or division by a vacuum zero. -/
noncomputable section
namespace AdS4CFT3.M2FIRankTwo.AxialTransform
open Finset PowerSeries
abbrev S:=PowerSeries ℝ
abbrev d:Derivation ℝ S S:=PowerSeries.derivative
abbrev x:S:=PowerSeries.X
def euler (f:S):S:=x*d f

theorem coeff_euler (n:ℕ)(f:S):coeff n (euler f)=n*coeff n f:=by
  cases n with
  | zero=>simp [euler,x,coeff_zero_eq_constantCoeff_apply]
  | succ n=>
    have e:coeff (n+1) (x*d f)=coeff n (d f):=by
      simpa only [pow_one,mul_comm x] using coeff_mul_X_pow (d f) 1 n
    rw [euler,e,coeff_derivative];push_cast;ring

/-- The first argument is the *linear* term in the downward coefficient
4n²+an+v; writing the differential operator using X∂ avoids
unnatural endpoint exceptions in coefficient extraction. -/
def ode (a:ℕ)(v:ℝ)(f:S):S:=
  4*euler (d f)+6*d f-4*euler (euler f)-(PowerSeries.C (a:ℝ))*euler f-PowerSeries.C v*f

theorem coeff_ode (a:ℕ)(v:ℝ)(f:S)(n:ℕ):
    coeff n (ode a v f)=((2*(n:ℝ)+2)*(2*n+3))*coeff (n+1) f-
      (4*(n:ℝ)^2+a*n+v)*coeff n f:=by
  simp only [ode,map_sub,map_add,coeff_ofNat_mul,coeff_euler,coeff_derivative,coeff_C_mul];ring

theorem as_gauss (a:ℕ)(v:ℝ)(f:S):
    ode a v f=4*x*(1-x)*d (d f)+(6-(4+PowerSeries.C (a:ℝ))*x)*d f-PowerSeries.C v*f:=by
  unfold ode euler
  rw [Derivation.leibniz]
  change 4*(x*d (d f))+6*d f-4*(x*(x*d (d f)+d f*d x))-
    PowerSeries.C (a:ℝ)*(x*d f)-PowerSeries.C v*f=_
  rw [show d x=1 from PowerSeries.derivative_X];ring

def binomialAxial (n:ℕ):ℝ:=(n.centralBinom:ℝ)/4^n
def B:S:=PowerSeries.mk binomialAxial
def G (ζ:ℝ):S:=PowerSeries.mk (fun n=>exactGap n ζ)
def H (ζ:ℝ):S:=B*G ζ

theorem binomial_step (n:ℕ):
    (2*(n:ℝ)+2)*binomialAxial (n+1)=(2*(n:ℝ)+1)*binomialAxial n:=by
  have e:((n:ℝ)+1)*((n+1).centralBinom:ℝ)=2*(2*(n:ℝ)+1)*(n.centralBinom:ℝ):=by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold binomialAxial;rw [pow_succ];field_simp;linear_combination 2*e

theorem B_first : 2*(1-x)*d B=B:=by
  rw [show 2*(1-x)*d B=2*d B-2*euler B by unfold euler;ring]
  ext n;simp only [map_sub,coeff_ofNat_mul,coeff_euler,coeff_derivative,B,coeff_mk]
  linear_combination binomial_step n

theorem B_second : 2*(1-x)*d (d B)=3*d B:=by
  have e:=congrArg d B_first
  have b:d (2*(1-x))= -2:=by
    rw [Derivation.leibniz,show d (2:S)=0 from d.map_natCast 2,map_sub,Derivation.map_one_eq_zero,
      show d x=1 from PowerSeries.derivative_X]
    simp
  rw [Derivation.leibniz,b] at e
  change (2*(1-x))*d (d B)+d B*(-2)=d B at e
  linear_combination e

theorem gap_step (n:ℕ)(ζ:ℝ):
    ((2*(n:ℝ)+2)*(2*n+3))*exactGap (n+1) ζ=
      (4*(n:ℝ)^2+4*n+(1+4*ζ^2))*exactGap n ζ:=by
  rw [exactGap,prod_range_succ,realFactor]
  change _=(4*(n:ℝ)^2+4*n+(1+4*ζ^2))*(∏i∈range n,realFactor i ζ)
  have hn:2*(n:ℝ)+2≠0:=by positivity
  have hm:2*(n:ℝ)+3≠0:=by positivity
  field_simp [hn,hm];ring

theorem true_gap_ode (ζ:ℝ):ode 4 (1+4*ζ^2) (G ζ)=0:=by
  ext n;rw [coeff_ode,map_zero];simp only [G,coeff_mk,Nat.cast_ofNat,sub_eq_zero];exact gap_step n ζ

theorem transformed_ode (ζ:ℝ):ode 8 (4+4*ζ^2) (H ζ)=0:=by
  let f:=G ζ
  have input:=true_gap_ode ζ
  change ode 4 (1+4*ζ^2) f=0 at input
  rw [as_gauss] at input
  rw [H,as_gauss]
  change 4*x*(1-x)*d (d (B*f))+(6-(4+PowerSeries.C (8:ℝ))*x)*d (B*f)-PowerSeries.C (4+4*ζ^2)*(B*f)=0
  simp only [Derivation.leibniz,map_add,smul_eq_mul] 
  simp only [Nat.cast_ofNat,map_add,map_mul,map_pow,map_one,map_ofNat] at input ⊢
  linear_combination B*input + (4*x*d f+3*f)*B_first + 2*x*f*B_second

theorem resummed_step (n:ℕ)(ζ:ℝ):
    ((2*(n:ℝ)+2)*(2*n+3))*coeff (n+1) (H ζ)=
    (4*((n:ℝ)+1)^2+4*ζ^2)*coeff n (H ζ):=by
  have e:=congrArg (coeff n) (transformed_ode ζ)
  rw [coeff_ode,map_zero] at e;push_cast at e;linear_combination e

def relativeMoment (j:ℕ)(ζ:ℝ):ℝ:=
  ∏m∈range j,(4*((m:ℝ)+1)^2+4*ζ^2)/((2*m+2)*(2*m+3))

theorem exact_resummation (n:ℕ)(ζ:ℝ):coeff n (H ζ)=relativeMoment n ζ:=by
  induction n with
  | zero=>simp [H,B,G,binomialAxial,exactGap,relativeMoment,coeff_mul,Nat.centralBinom]
  | succ n ih=>
    have e:=resummed_step n ζ
    rw [ih] at e;rw [relativeMoment,prod_range_succ]
    have hn:2*(n:ℝ)+2≠0:=by positivity
    have hm:2*(n:ℝ)+3≠0:=by positivity
    unfold relativeMoment at e
    rw [←mul_div_assoc,eq_div_iff (mul_ne_zero hn hm)]
    linear_combination e

#print axioms transformed_ode
#print axioms exact_resummation
end AdS4CFT3.M2FIRankTwo.AxialTransform
