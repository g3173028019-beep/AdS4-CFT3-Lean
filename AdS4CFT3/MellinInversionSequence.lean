import AdS4CFT3.MellinInversionFamily
/-! # Lorentzian inversion as finite moments at arbitrary integer spin
Shifted Legendre orthogonality is derived from the independent Mellin
recursion. For each numerator monomial its angular, π² and pure-resolvent
terms have separate, convergent analytic integrals. -/
namespace AdS4CFT3.MellinInversionSequence
open Real MeasureTheory Set Filter Finset MellinInversionZeta MellinInversionFubini MellinInversionResolvent
open MellinInversionFamily
noncomputable section
def a (n i:ℕ):ℚ:=MellinLegendre.A n i
theorem expand (n m:ℕ)(g:ℝ→ℝ)(hg:ContinuousOn g (Icc 0 1)):
  ∫t,L n t*t^m*g t ∂mu=∑i∈range (n+1),(a n i:ℝ)*(∫t,t^(i+m)*g t ∂mu):=by
  unfold L a;simp only [sum_mul]
  rw [integral_finsetSum _ (fun i _=>MellinInversionLegendre.ci (by fun_prop))]
  apply sum_congr rfl;intro i _;rw [←integral_const_mul];apply integral_congr_ae;filter_upwards with t;rw [pow_add];ring
theorem orthogonal (n m:ℕ)(hm:m<n):∫t,L n t*t^m ∂mu=0:=by
  have e:=expand n m (fun _=>1) continuousOn_const;simp only [mul_one,MellinInversionZeta.simple] at e
  have z:=MellinR4Support.s_zero (m+1) n (by omega) (by omega)
  rw [MellinLegendre.S_exp] at z;have q:=congrArg (fun a:ℚ=>(a:ℝ)) z
  push_cast at q;rw [e];push_cast;rw [←q];apply sum_congr rfl;intro i _;unfold a;ring
@[fun_prop] theorem cont (n:ℕ):Continuous (L n):=by unfold L;fun_prop
theorem rec (n m:ℕ)(hm:m<n){x:ℝ}(hx:0<x):x*st n m x+st n (m+1) x=0:=by
  have hd:∀t∈Icc (0:ℝ) 1,x+t≠0:=fun t ht=>by linarith [ht.1]
  unfold st;rw [←integral_const_mul,←integral_add (MellinInversionLegendre.ci (by fun_prop (disch:=exact hd))) (MellinInversionLegendre.ci (by fun_prop (disch:=exact hd))),←orthogonal n m hm]
  apply integral_congr_ae;filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have t':0<t:=ht.1;rw [pow_succ];field_simp <;>ring
theorem shift (n m:ℕ)(hm:m≤n){x:ℝ}(hx:0<x):x^m*st n 0 x=(-1)^m*st n m x:=by
  induction m with
  | zero=>simp
  | succ m ih=>rw [pow_succ,pow_succ,show x^m*x*st n 0 x=x*(x^m*st n 0 x) by ring,ih (by omega)]
               linear_combination (-1:ℝ)^m*rec n m (by omega) hx
theorem monomials (n m:ℕ){x:ℝ}(hx:0<x):st n m x=∑i∈range (n+1),(a n i:ℝ)*mono (i+m) x:=by
  have hd:∀t∈Icc (0:ℝ) 1,x+t≠0:=fun t ht=>by linarith [ht.1]
  unfold st;rw [expand _ _ _ (by fun_prop (disch:=exact hd))];simp only [mono,div_eq_mul_inv]
theorem subtracted (n m:ℕ)(hm:m<n){x:ℝ}(hx:0<x):st n m x=∑i∈range (n+1),(a n i:ℝ)*sub (i+m) x:=by
  have hd:∀t∈Icc (0:ℝ) 1,x+t≠0:=fun t ht=>by linarith [ht.1]
  have eq:st n m x=∫t,L n t*t^m*((x+t)⁻¹-(x+1)⁻¹) ∂mu:=by
    simp_rw [mul_sub];rw [integral_sub (MellinInversionLegendre.ci (by fun_prop (disch:=exact hd))) (MellinInversionLegendre.ci (by fun_prop)),integral_mul_const,orthogonal n m hm]
    simp [st]
  rw [eq,expand _ _ _ (by fun_prop (disch:=exact hd))];rfl
def sign (n:ℕ):ℚ:=(-1)^n
def P (n m:ℕ):ℚ:=∑i∈range (n+1),(sign m*a n i)/((i:ℚ)+m+1)^2
def Q (n m:ℕ):ℚ:=∑i∈range (n+1),(sign m*a n i)*H (i+m)/(2*((i:ℚ)+m)+1)
def W (n m:ℕ):ℚ:=∑i∈range (n+1),(sign m*a n i)/(3*(2*((i:ℚ)+m)+1))
def u (n m:ℕ)(x:ℝ):=x^m*st n 0 x
def v (n m:ℕ)(x:ℝ):=x^m*st n 0 x*MellinInversionFubini.theta x
theorem u_eq (n m:ℕ)(hm:m<n):u n m=ᵐ[nu] fun x=>∑i∈range (n+1),((sign m:ℝ)*(a n i:ℝ))*sub (i+m) x:=by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [u,shift n m (by omega) hx,subtracted n m hm hx,mul_sum]
  unfold sign;push_cast;apply sum_congr rfl;intro i _;ring
theorem v_eq (n m:ℕ)(hm:m<n):v n m=ᵐ[nu] fun x=>∑i∈range (n+1),((sign m:ℝ)*(a n i:ℝ))*ang (i+m) x:=by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [v,shift n m (by omega) hx,monomials n m hx,mul_sum,sum_mul]
  unfold sign;push_cast;apply sum_congr rfl;intro i _;unfold ang;ring
theorem ui (n m:ℕ)(hm:m<n):Integrable (u n m) nu:=
  (integrable_finsetSum _ (fun i _=>(pure_int (i+m)).const_mul ((sign m:ℝ)*(a n i:ℝ)))).congr (u_eq n m hm).symm
theorem vi (n m:ℕ)(hm:m<n):Integrable (v n m) nu:=
  (integrable_finsetSum _ (fun i _=>(angular_int (i+m)).const_mul ((sign m:ℝ)*(a n i:ℝ)))).congr (v_eq n m hm).symm
theorem up (n m:ℕ)(hm:m<n):∫x,u n m x ∂nu=(P n m:ℝ):=by
  rw [integral_congr_ae (u_eq n m hm),integral_finsetSum _ (fun i _=>(pure_int _).const_mul _)]
  simp only [integral_const_mul,pure,P,Rat.cast_sum,Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_one,Nat.cast_add]
  apply sum_congr rfl;intro i _;ring
theorem vp (n m:ℕ)(hm:m<n):∫x,v n m x ∂nu=(Q n m:ℝ)+(W n m:ℝ)*π^2:=by
  rw [integral_congr_ae (v_eq n m hm),integral_finsetSum _ (fun i _=>(angular_int _).const_mul _)]
  simp only [integral_const_mul,angular,Q,W,Rat.cast_sum,Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat,Nat.cast_add]
  rw [sum_mul,←sum_add_distrib];apply sum_congr rfl;intro i _;field_simp <;>ring
#print axioms vp
end
end AdS4CFT3.MellinInversionSequence
