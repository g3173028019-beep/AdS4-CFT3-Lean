import AdS4CFT3.MellinInversionFubini
/-! # Integer-spin Lorentzian Stieltjes block and the annihilated polynomial part
At protected spin ℓ=4, h=7 and the numerator is the shifted Legendre
polynomial P₆(1−2t). Its six vanishing power moments justify the subtractions
*before* moving the x-integral through a finite linear combination. -/
namespace AdS4CFT3.MellinInversionLegendre
open Real MeasureTheory Set Filter Finset MellinInversionZeta MellinInversionFubini
noncomputable section
def c (k:ℕ):ℚ:=MellinLegendre.A 6 k
def leg (t:ℝ):=∑i∈range 7,(c i:ℝ)*t^i
theorem eqpoly (t:ℝ):leg t=1-42*t+420*t^2-1680*t^3+3150*t^4-2772*t^5+924*t^6:=by
  norm_num [leg,c,MellinLegendre.A,Finset.sum_range_succ,Nat.choose];ring
@[fun_prop] theorem cont:Continuous leg:=by unfold leg;fun_prop
theorem ci {f:ℝ→ℝ}(h:ContinuousOn f (Icc 0 1)):Integrable f mu:=by
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1;exact h.intervalIntegrable_of_Icc zero_le_one
theorem expand (m:ℕ)(g:ℝ→ℝ)(hg:ContinuousOn g (Icc 0 1)):
  ∫t,leg t*t^m*g t ∂mu=∑i∈range 7,(c i:ℝ)*(∫t,t^(i+m)*g t ∂mu):=by
  unfold leg;simp only [sum_mul]
  rw [integral_finsetSum _ (fun i _=>ci (by fun_prop))]
  apply sum_congr rfl;intro i _
  rw [←integral_const_mul];apply integral_congr_ae;filter_upwards with t;rw [pow_add];ring
theorem orthogonal (m:ℕ)(hm:m<6):∫t,leg t*t^m ∂mu=0:=by
  have e:=expand m (fun _=>1) continuousOn_const;simp only [mul_one,simple] at e
  have z:∑i∈range 7,c i/((i:ℚ)+m+1)=0:=by interval_cases m <;>decide +kernel
  have q:=congrArg (fun x:ℚ=>(x:ℝ)) z;push_cast at q
  rw [e];push_cast;convert q using 1;apply sum_congr rfl;intro i _;ring
def st (m:ℕ)(x:ℝ):=∫t,leg t*t^m*(x+t)⁻¹ ∂mu
theorem contiguous (m:ℕ)(hm:m<6){x:ℝ}(hx:0<x):x*st m x+st (m+1) x=0:=by
  have hd:∀t∈Icc (0:ℝ) 1,x+t≠0:=fun t ht=>by linarith [ht.1]
  unfold st;rw [←integral_const_mul,←integral_add (ci (by fun_prop (disch:=exact hd))) (ci (by fun_prop (disch:=exact hd))),←orthogonal m hm]
  apply integral_congr_ae;filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have t':0<t:=ht.1;rw [pow_succ];field_simp <;>ring
theorem shift (m:ℕ)(hm:m≤6){x:ℝ}(hx:0<x):x^m*st 0 x=(-1)^m*st m x:=by
  induction m with
  | zero=>simp
  | succ m ih=>
    rw [pow_succ,pow_succ,show x^m*x*st 0 x=x*(x^m*st 0 x) by ring,ih (by omega)]
    linear_combination (-1:ℝ)^m*contiguous m (by omega) hx
theorem monomials (m:ℕ){x:ℝ}(hx:0<x):st m x=∑i∈range 7,(c i:ℝ)*mono (i+m) x:=by
  have hd:∀t∈Icc (0:ℝ) 1,x+t≠0:=fun t ht=>by linarith [ht.1]
  unfold st;rw [expand m _ (by fun_prop (disch:=exact hd))];simp only [mono,div_eq_mul_inv]
theorem subtracted (m:ℕ)(hm:m<6){x:ℝ}(hx:0<x):st m x=∑i∈range 7,(c i:ℝ)*sub (i+m) x:=by
  have hd:∀t∈Icc (0:ℝ) 1,x+t≠0:=fun t ht=>by linarith [ht.1]
  have eq:st m x=∫t,leg t*t^m*((x+t)⁻¹-(x+1)⁻¹) ∂mu:=by
    simp_rw [mul_sub];rw [integral_sub (ci (by fun_prop (disch:=exact hd))) (ci (by fun_prop)),integral_mul_const,orthogonal m hm]
    simp [st]
  rw [eq,expand m _ (by fun_prop (disch:=exact hd))];rfl
#print axioms subtracted
end
end AdS4CFT3.MellinInversionLegendre
