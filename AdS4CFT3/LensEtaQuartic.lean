import AdS4CFT3.LensEtaImages
/-! Exact finite Fourier transform of the quartic periodic Bernoulli
combination needed for the seven-dimensional Dirac eta invariant.
No trigonometric summation or choice of primitive generator is needed. -/
noncomputable section
namespace AdS4CFT3.LensEtaQuartic
open scoped BigOperators
def quart (K x : ℂ) : ℂ := x*(K-x)*(x*(K-x)+2)
def constantPart (K : ℂ) : ℂ := (K^4+10*K^2-11)/(720*K)
def coeff (K x : ℂ) : ℂ := constantPart K - quart K x/(24*K)

private def d1 (K x:ℂ):ℂ:=2*K^2*x+K^2-6*K*x^2-6*K*x+4*x^3+6*x^2-1
private def d2 (K x:ℂ):ℂ:=2*K^2-12*K*x-12*K+12*x^2+24*x+10
private def d3 (K x:ℂ):ℂ:= -12*K+24*x+36
private def prim (K z x:ℂ):ℂ:=
 -((1-z)^4*quart K x+z*(1-z)^3*d1 K x+z^2*(1-z)^2*d2 K x+z^3*(1-z)*d3 K x+24*z^4)

private theorem shifted (K z x:ℂ):z*prim K z (x+1)-prim K z x=(1-z)^5*quart K x:=by
  unfold prim d1 d2 d3 quart;ring
private theorem boundary (K z:ℂ):prim K z K-prim K z 0= -24*K*z^2*(1-z):=by
  unfold prim d1 d2 d3 quart;ring

private theorem telescope (K z:ℂ) (n:ℕ):z^n*prim K z n-prim K z 0=
    (1-z)^5*∑r∈Finset.range n,quart K r*z^r:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [Finset.sum_range_succ,pow_succ,Nat.cast_succ]
    linear_combination ih + z^n*shifted K z n

private def primitive (K x:ℂ):ℂ:=(6*x^5-15*x^4+10*x^3-x)/30-
 K*x^2*(x-1)^2/2+(K^2-2)*x*(x-1)*(2*x-1)/6+K*x*(x-1)
private theorem primitive_step (K x:ℂ):primitive K (x+1)-primitive K x=quart K x:=by
  unfold primitive quart;ring
private theorem primitive_end (K:ℂ):primitive K K=K*(K^4+10*K^2-11)/30:=by
  unfold primitive;ring
private theorem quart_sum (K:ℂ) (n:ℕ):∑r∈Finset.range n,quart K r=primitive K n:=by
  induction n with
  | zero=>simp [primitive]
  | succ n ih=>rw [Finset.sum_range_succ,ih,Nat.cast_succ];linear_combination -(primitive_step K n)

theorem weighted (k:ℕ) {z:ℂ} (hz:z^k=1) (hne:z≠1):
    (∑r∈Finset.range k,quart k r*z^r)= -24*(k:ℂ)*z^2/(1-z)^4:=by
  have hn:1-z≠0:=sub_ne_zero.mpr (Ne.symm hne)
  apply (eq_div_iff (pow_ne_zero _ hn)).mpr
  apply mul_left_cancel₀ hn
  calc
    _=(1-z)^5*(∑r∈Finset.range k,quart k r*z^r):=by ring
    _=_:=by rw [←telescope (k:ℂ) z k,hz,one_mul,boundary];ring

/-- Fourier transform on the complete set of k-th roots (the identity
coefficient vanishes due to the normalized constant term). -/
theorem transform (k:ℕ) [NeZero k] {z:ℂ} (hz:z^k=1):
    (∑r∈Finset.range k, coeff k r*z^r)=if z=1 then 0 else z^2/(1-z)^4:=by
  have hk:(k:ℂ)≠0:=by exact_mod_cast NeZero.ne k
  have e:(∑r∈Finset.range k,coeff k r*z^r)=
      constantPart k*(∑r∈Finset.range k,z^r)-(∑r∈Finset.range k,quart k r*z^r)/(24*(k:ℂ)):=by
    rw [Finset.mul_sum,Finset.sum_div,←Finset.sum_sub_distrib];apply Finset.sum_congr rfl
    intro r _;unfold coeff;ring
  rw [e];by_cases h:z=1
  · subst z; simp only [if_true,one_pow,mul_one,Finset.sum_const,Finset.card_range,nsmul_eq_mul,quart_sum,primitive_end]
    unfold constantPart;field_simp;ring
  · rw [if_neg h,weighted k hz h];have a:=geom_sum_mul z k
    rw [hz,sub_self] at a
    have j:=(mul_eq_zero.mp a).resolve_right (sub_ne_zero.mpr h)
    rw [j,mul_zero,zero_sub];field_simp

end AdS4CFT3.LensEtaQuartic
#print axioms AdS4CFT3.LensEtaQuartic.transform
