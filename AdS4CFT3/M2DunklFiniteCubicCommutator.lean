import AdS4CFT3.M2DunklFiniteQuadraticWard
import AdS4CFT3.M2DunklFiniteCubicRadialRows
/-! # The cubic–cubic protected commutator before spherical restriction
The rank-independent free-algebra step separates the six actual
Weyl orderings from a diagonal contact C² and its derivative. Unlike
a one-particle Weyl algebra, [D_i,x_i] is not central at N>1. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset MvPolynomial
variable {N:ℕ}
def tracePosition (N m:ℕ):Endo N:=LinearMap.mulLeft ℂ (powerSum N m)
def traceMomentum (N:ℕ)(c:ℂ)(m:ℕ):Endo N:=∑i:Fin N,(D c i)^m
def sixQuartic {A:Type*}[Ring A](d x:A):A:=
  d*d*x*x+d*x*d*x+d*x*x*d+x*d*d*x+x*d*x*d+x*x*d*d
def sixTrace (N:ℕ)(c:ℂ):Endo N:=∑i:Fin N,sixQuartic (D c i) (coordinate i)
def colorContact (c:ℂ)(i:Fin N):Endo N:=bracket (D c i) (coordinate i)

theorem position_power (i:Fin N)(m:ℕ)(P:Wave N):
    ((coordinate i)^m) P=(X i)^m*P:=by
  induction m with
  | zero=>simp
  | succ m ih=>
    rw [pow_succ',Module.End.mul_apply,ih,pow_succ'];change X i*((X i)^m*P)=(X i*(X i)^m)*P;ring

theorem position_trace_is_operator_sum (m:ℕ):tracePosition N m=∑i:Fin N,(coordinate i)^m:=by
  apply LinearMap.ext;intro P
  change powerSum N m*P=_
  simp only [LinearMap.sum_apply,position_power,powerSum,Finset.sum_mul]

theorem contact_cubic_coordinate (c:ℂ)(i:Fin N):
    bracket (D c i) (tracePosition N 3)=3*(coordinate i)^2:=by
  apply LinearMap.ext;intro P
  change D c i (powerSum N 3*P)-powerSum N 3*D c i P=(((3:Endo N)*(coordinate i)^2):Endo N) P
  have grad:pderiv i (powerSum N 3)=3*(X i)^2:=by
    rw [power_gradient 2 i,C_eq_natCast];norm_num
  rw [invariant_multiplier _ _ _ _ (powers_are_invariant _),grad,add_sub_cancel_right]
  rw [show (3:Endo N)=1+1+1 by norm_num,add_mul,add_mul,LinearMap.add_apply,LinearMap.add_apply]
  simp only [one_mul,position_power];ring

theorem cubed_power_contact {A:Type*}[Ring A](d x q:A)(hq:bracket d q=3*x^2):
    bracket (d^3) q=3*(d^2*x^2+d*x^2*d+x^2*d^2):=by
  calc
    _=d^2*bracket d q+d*bracket d q*d+bracket d q*d^2:=by unfold bracket;noncomm_ring
    _=_:=by rw [hq];noncomm_ring

/-- The free-algebra reduction. It explicitly keeps the noncentral
exchange commutator [C,x]. -/
theorem primitive_nonlinear_identity {A:Type*}[Ring A](d x q:A)(hq:bracket d q=3*x^2):
    2*bracket (d^3) q-3*sixQuartic d x=
      3*((bracket d x)^2+anti d (bracket (bracket d x) x)):=by
  rw [cubed_power_contact d x q hq];unfold sixQuartic anti bracket;noncomm_ring

theorem cubic_trace_reduction (c:ℂ):
    2*bracket (traceMomentum N c 3) (tracePosition N 3)-3*sixTrace N c=
      3*(∑i:Fin N,((colorContact c i)^2+anti (D c i) (bracket (colorContact c i) (coordinate i)))):=by
  unfold traceMomentum sixTrace;rw [bracket_sum_left,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _=>primitive_nonlinear_identity (D c i) (coordinate i) _
    (contact_cubic_coordinate c i)

/-- Select the x²d² coefficient of the genuine noncommutative
power pencil by diagonal/antidiagonal fourth-order polarizations. -/
theorem genuine_quartic_coefficient {A:Type*}[Ring A](d x:A):
    (x+d)^4+(x-d)^4-2*x^4-2*d^4=2*sixQuartic d x:=by
  unfold sixQuartic;noncomm_ring

#print axioms cubic_trace_reduction
#print axioms genuine_quartic_coefficient
end AdS4CFT3.M2DunklFinite
