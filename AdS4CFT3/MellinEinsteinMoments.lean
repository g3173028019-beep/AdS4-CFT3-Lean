import AdS4CFT3.MellinEinsteinLog
/-! # Actual Mellin–Stieltjes moments for the pure Einstein one-loop cut
The top angular monomial at physical ℓ=2 saturates m=n: it still converges
although its *pure* moment does not. The logarithm instead has m+1≤n. -/
namespace AdS4CFT3.MellinEinsteinMoments
open Real MeasureTheory Set Filter Finset MellinInversionZeta MellinInversionResolvent
open MellinInversionFubini (mono)
open MellinInversionSequence
open MellinInversionFamily (st)
noncomputable section
theorem angular_eq (n m:ℕ)(hm:m≤n):v n m=ᵐ[nu] fun x=>∑i∈range (n+1),((sign m:ℝ)*(a n i:ℝ))*MellinInversionFubini.ang (i+m) x:=by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [v,shift n m hm hx,monomials n m hx,mul_sum,sum_mul]
  unfold sign;push_cast;apply sum_congr rfl;intro i _;unfold MellinInversionFubini.ang;ring
theorem vi_top (n m:ℕ)(hm:m≤n):Integrable (v n m) nu:=
  (integrable_finsetSum _ (fun i _=>(MellinInversionFubini.angular_int (i+m)).const_mul ((sign m:ℝ)*(a n i:ℝ)))).congr (angular_eq n m hm).symm
theorem vp_top (n m:ℕ)(hm:m≤n):∫x,v n m x ∂nu=(Q n m:ℝ)+(W n m:ℝ)*π^2:=by
  rw [integral_congr_ae (angular_eq n m hm),integral_finsetSum _ (fun i _=>(MellinInversionFubini.angular_int _).const_mul _)]
  simp only [integral_const_mul,MellinInversionFubini.angular,Q,W,Rat.cast_sum,Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat,Nat.cast_add]
  rw [sum_mul,←sum_add_distrib];apply sum_congr rfl;intro i _;field_simp <;>ring
def w (n m:ℕ)(x:ℝ):=u n m x*log (1+x)
def L (n m:ℕ):ℚ:=∑i∈range (n+1),(sign (m+1)*a n i)*H (i+(m+1))/(i+(m+1):ℚ)
theorem log_eq (n m:ℕ)(hm:m+1≤n):w n m=ᵐ[nu] fun x=>∑i∈range (n+1),((sign (m+1):ℝ)*(a n i:ℝ))*MellinEinsteinLog.logMoment (i+(m+1)) x:=by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have h:0<x:=hx
  have e:w n m x=x^(m+1)*st n 0 x*MellinEinsteinLog.logker x:=by unfold w u MellinEinsteinLog.logker;rw [pow_succ];field_simp <;>ring
  rw [e,shift n (m+1) hm hx,monomials n (m+1) hx,mul_sum,sum_mul]
  unfold sign;push_cast;apply sum_congr rfl;intro i _;unfold MellinEinsteinLog.logMoment;ring
theorem wi (n m:ℕ)(hm:m+1≤n):Integrable (w n m) nu:=
  (integrable_finsetSum _ (fun i _=>(MellinEinsteinLog.integrable (i+(m+1)) (by omega)).const_mul ((sign (m+1):ℝ)*(a n i:ℝ)))).congr (log_eq n m hm).symm
theorem wp (n m:ℕ)(hm:m+1≤n):∫x,w n m x ∂nu=(L n m:ℝ):=by
  rw [integral_congr_ae (log_eq n m hm),integral_finsetSum _ (fun i _=>(MellinEinsteinLog.integrable (i+(m+1)) (by omega)).const_mul _)]
  simp only [integral_const_mul]
  have val (i:ℕ):∫x,MellinEinsteinLog.logMoment (i+(m+1)) x ∂nu=(H (i+(m+1)):ℝ)/(i+(m+1):ℕ):=MellinEinsteinLog.integral _ (by omega)
  simp_rw [val]
  unfold L;push_cast;apply sum_congr rfl;intro i _;ring
#print axioms vp_top
#print axioms wp
end
end AdS4CFT3.MellinEinsteinMoments
