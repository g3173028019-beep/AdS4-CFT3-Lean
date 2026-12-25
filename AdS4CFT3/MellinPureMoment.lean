import AdS4CFT3.MellinInversionTower
/-! # A universal pure moment in factored form
The squared-resolvent Legendre sum is the confluent (differentiated) version
of the primary recursion. Orthogonality then supplies an exact initial value
and a first-order spin recursion, yielding the beta-factorial product. -/
namespace AdS4CFT3.MellinPureMoment
open Finset MellinLegendre
open MellinInversionSequence (P)
noncomputable section
def T (c:ℚ)(n:ℕ):ℚ:=∑i∈range (n+1),A n i/((i:ℚ)+c)^2
theorem confluence {c:ℚ}(hc:0<c)(h:ℕ):
    (c+h+1)*T c (h+1)-((h:ℚ)+1-c)*T c h=S c (h+1)+S c h:=by
  have p:(∑i∈range (h+2),A h i/((i:ℚ)+c)^2)=T c h:=by rw [sum_range_succ];simp [T,A]
  have q:(∑i∈range (h+2),A h i/((i:ℚ)+c))=S c h:=by rw [sum_range_succ,S_exp];simp [A]
  rw [←p,←q,T,S_exp,mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl;intro i hi;have e:=A_rec h i (by simp only [mem_range] at hi;omega)
  have hn:((i:ℚ)+c)≠0:=by positivity
  field_simp [hn];linear_combination e
theorem before (m h:ℕ)(hh:h≤m):S ((m:ℚ)+1) h=
    (-1)^h*(m.factorial:ℚ)^2/((m-h).factorial*(m+h+1).factorial:ℚ):=by
  induction h with
  | zero=>
    norm_num [S_exp,A,Nat.factorial_succ];field_simp [Nat.factorial_ne_zero] <;>ring
  | succ h ih=>
    have r:=recur (c:=(m:ℚ)+1) (by positivity) h
    have iso:S ((m:ℚ)+1) (h+1)=((h:ℚ)+1-((m:ℚ)+1))*S ((m:ℚ)+1) h/((m:ℚ)+1+h+1):=by
      apply (eq_div_iff (by positivity)).2;linear_combination r
    have fc:((m-h).factorial:ℚ)=((m:ℚ)-h)*((m-(h+1)).factorial:ℚ):=by
      conv_lhs=>rw [show m-h=m-(h+1)+1 by omega,Nat.factorial_succ]
      push_cast [Nat.cast_sub hh];ring
    have nz:(m:ℚ)-h≠0:=sub_ne_zero.mpr (by exact_mod_cast (show h<m by omega).ne')
    rw [iso,ih (by omega),fc,show m+(h+1)+1=m+h+1+1 by omega,Nat.factorial_succ (m+h+1),pow_succ]
    push_cast;field_simp [nz,Nat.factorial_ne_zero] <;>ring
theorem P_eq (n m:ℕ):P n m=(-1)^m*T ((m:ℚ)+1) n:=by
  unfold P T;rw [mul_sum];apply sum_congr rfl;intro i _;unfold MellinInversionSequence.sign MellinInversionSequence.a
  rw [show (i:ℚ)+m+1=i+((m:ℚ)+1) by ring];ring
theorem residue (m:ℕ):P (m+1) m=(m.factorial:ℚ)^2/(2*m+2).factorial:=by
  have z:=MellinR4Support.s_zero (m+1) (m+1) (by omega) (by omega);push_cast at z
  have e:=confluence (c:=(m:ℚ)+1) (by positivity) m
  rw [z,before m m (by omega)] at e
  simp only [Nat.sub_self,sub_self,Nat.factorial_zero,Nat.cast_one,one_mul,sub_self,zero_mul,sub_zero,zero_add] at e
  have den:(2*m+2).factorial=(2*m+2)*(m+m+1).factorial:=by rw [show 2*m+2=(m+m+1)+1 by omega,Nat.factorial_succ]
  rw [P_eq,den];push_cast
  have h:((-1:ℚ)^m)*(-1)^m=1:=by rw [←mul_pow];norm_num
  apply (eq_div_iff (by positivity)).2
  field_simp [Nat.factorial_ne_zero] at e
  linear_combination (-1:ℚ)^m*e+(m.factorial:ℚ)^2*h
theorem evolve (n m:ℕ)(hm:m<n):((n:ℚ)+m+2)*P (n+1) m=((n:ℚ)-m)*P n m:=by
  have a:=MellinR4Support.s_zero (m+1) n (by omega) (by omega);have b:=MellinR4Support.s_zero (m+1) (n+1) (by omega) (by omega)
  push_cast at a b
  have e:=confluence (c:=(m:ℚ)+1) (by positivity) n;rw [a,b,add_zero] at e
  rw [P_eq,P_eq];linear_combination (-1:ℚ)^m*e
theorem exact_moment (m k:ℕ):P (m+k+1) m=(m.factorial:ℚ)^2*k.factorial/(2*m+k+2).factorial:=by
  induction k with
  | zero=>simpa using residue m
  | succ k ih=>
    have e:=evolve (m+k+1) m (by omega)
    rw [ih] at e;push_cast at e
    rw [Nat.factorial_succ k,show 2*m+(k+1)+2=(2*m+k+2)+1 by omega,Nat.factorial_succ (2*m+k+2)]
    push_cast;apply (eq_div_iff (by positivity)).2
    field_simp [Nat.factorial_ne_zero] at e
    linear_combination e
#print axioms exact_moment
end
end AdS4CFT3.MellinPureMoment
