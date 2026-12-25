import AdS4CFT3.TwistedUniversalFlavorQuartic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
/-! # Full Hessian and cubic tensor at the universal charge saddle
For every tangent direction to the three-dimensional chemical-potential
simplex, the Hessian is exactly zero. The first generic displacement is
cubic: -e₃(v)/d². The two-SU(2) slice e₃=0 is therefore unusually flat;
the cubic can have either sign on physical positive angles. -/
noncomputable section
namespace AdS4CFT3.Twisted.UniversalFlavor
open Charges Real Filter
open scoped Topology ContDiff
def eTwo (v:Charges):ℝ:=v.a*v.b+v.a*v.c+v.a*v.d+v.b*v.c+v.b*v.d+v.c*v.d
def displaced (d:ℝ)(v:Charges)(t:ℝ):Charges:=line (equalCharges d) v t
def shellShape (d:ℝ)(v:Charges)(t:ℝ):ℝ:=entropyShape (displaced d v t)
def polyRem (d:ℝ)(v:Charges)(t:ℝ):ℝ:= -8*d^3*v.T+
  t*(4*d^2*(eTwo v)^2-16*d^2*v.prod)+t^2*(4*d*eTwo v*v.T)+t^3*v.T^2
private theorem invariant_square {x:Charges}(h:x.positive):(entropyShape x)^2*x.prod=x.T^2:=by
  have id:x.prod*weighted x (equalCharges 1)=x.T:=by
    unfold prod weighted equalCharges T;field_simp [h.1.ne',h.2.1.ne',h.2.2.1.ne',h.2.2.2.ne'];ring
  unfold entropyShape;rw [mul_pow,Real.sq_sqrt (prod_pos h).le,←id];ring
private theorem sym_poly (d t:ℝ)(v:Charges)(sum:v.sum=0):
    (displaced d v t).prod=d^4+d^2*eTwo v*t^2+d*v.T*t^3+v.prod*t^4 ∧
    (displaced d v t).T=4*d^3+2*d*eTwo v*t^2+v.T*t^3:=by
  have e:v.d= -(v.a+v.b+v.c):=by unfold Charges.sum at sum;linarith
  unfold displaced line equalCharges prod T eTwo
  constructor <;>dsimp only <;>rw [e] <;>ring
theorem cubic_polynomial (d t:ℝ)(v:Charges)(sum:v.sum=0)(h:(displaced d v t).positive):
    (shellShape d v t-4*d)*((displaced d v t).prod*(shellShape d v t+4*d))=t^3*polyRem d v t:=by
  let U:=shellShape d v t
  have id:=invariant_square h;change U^2*(displaced d v t).prod=(displaced d v t).T^2 at id
  obtain ⟨q,e⟩:=sym_poly d t v sum
  change (U-4*d)*((displaced d v t).prod*(U+4*d))=_
  calc
    _=U^2*(displaced d v t).prod-16*d^2*(displaced d v t).prod:=by ring
    _=_:=by rw [id,e,q];unfold polyRem;ring
private theorem live_pos {d:ℝ}(hd:0<d)(v:Charges):∀ᶠ t:ℝ in 𝓝 0,(displaced d v t).positive:=by
  have l(a:ℝ):∀ᶠ t:ℝ in 𝓝 0,0<d+t*a:=by
    have c:ContinuousAt (fun t:ℝ=>d+t*a) 0:=by fun_prop
    exact c.eventually (lt_mem_nhds (by simpa using hd))
  filter_upwards [l v.a,l v.b,l v.c,l v.d] with t a b c e;exact ⟨a,b,c,e⟩
theorem central_value {d:ℝ}(hd:0<d)(v:Charges):shellShape d v 0=4*d:=by
  unfold shellShape entropyShape displaced line equalCharges prod weighted;simp only [zero_mul,add_zero]
  rw [show d*d*d*d=(d^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
  field_simp;norm_num
def remainder (d:ℝ)(v:Charges)(t:ℝ):ℝ:=polyRem d v t/((displaced d v t).prod*(shellShape d v t+4*d))
theorem cubic_germ {d:ℝ}(hd:0<d)(v:Charges)(hv:v.sum=0):
    (shellShape d v)=ᶠ[𝓝 0] (fun t=>4*d+t^3*remainder d v t) ∧
    ContDiffAt ℝ 3 (remainder d v) 0 ∧ remainder d v 0= -v.T/d^2:=by
  have p:ContDiffAt ℝ 3 (fun t=>(displaced d v t).prod) 0:=by unfold displaced line equalCharges prod;fun_prop
  have p0:(displaced d v 0).prod=d^4:=by unfold displaced line equalCharges prod;simp;ring
  have c:ContDiffAt ℝ 3 (shellShape d v) 0:=by
    apply ContDiffAt.mul (p.sqrt (by rw [p0];positivity))
    unfold displaced line equalCharges weighted;fun_prop (disch:=simp [hd.ne'])
  have v0:=central_value hd v
  refine ⟨?_,?_,?_⟩
  · filter_upwards [live_pos hd v] with t pos
    have eq:=cubic_polynomial d t v hv pos
    have pp:=prod_pos pos
    have S:0<shellShape d v t:=by
      change 0<Real.sqrt (displaced d v t).prod*weighted (displaced d v t) (equalCharges 1)
      exact mul_pos (Real.sqrt_pos.mpr pp) (add_pos (add_pos (add_pos (one_div_pos.mpr pos.1) (one_div_pos.mpr pos.2.1)) (one_div_pos.mpr pos.2.2.1)) (one_div_pos.mpr pos.2.2.2))
    unfold remainder;field_simp [pp.ne',(by linarith: shellShape d v t+4*d≠0)]
    linear_combination eq
  · unfold remainder;apply ContDiffAt.div
    · unfold polyRem;fun_prop
    · exact p.mul (c.add contDiffAt_const)
    · rw [p0,v0];positivity
  · rw [remainder,polyRem,p0,v0];field_simp [hd.ne'];ring
theorem universal_hessian_and_cubic {d:ℝ}(hd:0<d)(v:Charges)(hv:v.sum=0):
    iteratedDeriv 2 (shellShape d v) 0=0 ∧ iteratedDeriv 3 (shellShape d v) 0= -6*v.T/d^2:=by
  obtain ⟨ev,cr,c0⟩:=cubic_germ hd v hv
  constructor
  · rw [ev.iteratedDeriv_eq 2,iteratedDeriv_const_add (by decide:0<2)]
    change iteratedDeriv 2 ((fun t:ℝ=>t^3)*remainder d v) 0=_
    rw [iteratedDeriv_mul (by fun_prop) (cr.of_le (by decide))]
    norm_num [Finset.sum_range_succ,iteratedDeriv_pow]
  · rw [ev.iteratedDeriv_eq 3,iteratedDeriv_const_add (by decide:0<3)]
    change iteratedDeriv 3 ((fun t:ℝ=>t^3)*remainder d v) 0=_
    rw [iteratedDeriv_mul (by fun_prop) cr]
    norm_num [Finset.sum_range_succ,iteratedDeriv_pow,Nat.descFactorial,c0];ring
theorem genuine_cubic_direction {d:ℝ}(hd:0<d):
    iteratedDeriv 3 (shellShape d ⟨1,1,1,-3⟩) 0=48/d^2:=by
  rw [(universal_hessian_and_cubic hd _ (show (⟨1,1,1,-3⟩:Charges).sum=0 by norm_num [sum])).2];norm_num [T]
#print axioms universal_hessian_and_cubic
#print axioms genuine_cubic_direction
end AdS4CFT3.Twisted.UniversalFlavor
