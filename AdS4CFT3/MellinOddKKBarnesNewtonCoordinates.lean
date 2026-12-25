import AdS4CFT3.MellinOddKKBarnesCrossedMoment
import AdS4CFT3.MellinOddKKNewtonChargeFilter
/-!
# Angular Newton coordinates before and after exchanging the Mellin legs

The true quadrature samples the angular variable t=τ/4+v at t=-m.
For a rising monomial (t)_k its Newton coordinates are exactly a
Kronecker delta. For the crossed monomial (α-t)_k, all coefficients
are recovered from the *same* mesh by finite differences. No
repeated evaluation of a physical charge node is involved.
-/
namespace AdS4CFT3.MellinOddKKBarnesNewtonCoordinates
open Finset Polynomial
open MellinOddKKCompositionQuadrature (poch poch_neg_nat)
open MellinOddKKBarnesCrossedMoment (signed)
open MellinOddKKChargeReadout (newton₀)

noncomputable def rising (x:ℚ[X]):ℕ→ℚ[X]
  | 0=>1
  | n+1=>(x+C (n:ℚ))*rising x n
theorem evaluated (x:ℚ[X]) (m:ℚ) (n:ℕ):(rising x n).eval m=poch (x.eval m) n:=by
  induction n with
  | zero=>simp [rising,poch]
  | succ n ih=>simp only [rising,eval_mul,eval_add,eval_C,ih,poch]
theorem degree {x:ℚ[X]} (lin:x.natDegree≤1) (n:ℕ):(rising x n).natDegree≤n:=by
  induction n with
  | zero=>simp [rising]
  | succ n ih=>
    exact (natDegree_mul_le ..).trans (by
      have D:(x+C (n:ℚ)).natDegree≤1:=(natDegree_add_le ..).trans (max_le lin (by simp))
      omega)

theorem negative (m k:ℕ) (le:k≤m):poch (-(m:ℚ)) k=(-1:ℚ)^k*(m.descFactorial k:ℚ):=by
  induction k with
  | zero=>simp [poch]
  | succ k ih=>
    rw [poch,ih (by omega),Nat.descFactorial_succ,pow_succ,Nat.cast_mul,Nat.cast_sub (by omega : k≤m)]
    ring
theorem base_coordinate (k s:ℕ):
    newton₀ (fun m=>poch (-(m:ℚ)) k) s=if s=k then 1 else 0:=by
  rcases lt_trichotomy s k with low|eq|high
  · rw [if_neg low.ne];unfold newton₀;dsimp only
    rw [sum_eq_zero (fun m hm=>by rw [poch_neg_nat (by have:=mem_range.mp hm;omega : m<k)];ring),zero_div]
  · subst s;rw [if_pos rfl];unfold newton₀;dsimp only
    rw [sum_eq_single_of_mem k (mem_range.mpr (by omega))]
    · rw [negative _ _ (by omega),Nat.descFactorial_self,Nat.choose_self,Nat.cast_one]
      have E:(-1:ℚ)^k*(-1)^k=1:=by rw [←mul_pow];norm_num
      simp only [mul_one,←mul_assoc,E,one_mul,div_self (show (k.factorial:ℚ)≠0 by positivity)]
    · intro j hj ne;rw [poch_neg_nat (by have:=mem_range.mp hj;omega : j<k)];ring
  · rw [if_neg high.ne'];unfold newton₀
    have E:=MellinOddKKNewtonChargeFilter.killed (b:=rising (-X) k) (k:=s)
      ((degree (x:=-X) (by simp) k).trans_lt high)
    simp only [MellinOddKKNewtonChargeFilter.moment,MellinOddKKFusedWardSource.sign,
      evaluated,eval_neg,eval_X] at E
    rw [E,zero_div]

def opposite (a:ℚ) (k s:ℕ):ℚ:=(-1)^s*(k.choose s:ℚ)*poch (a+s) (k-s)
theorem difference (a:ℚ) (k:ℕ):
    fwdDiff (1:ℕ) (fun m:ℕ=>poch (a+m) (k+1))=(k+1:ℚ) • (fun m:ℕ=>poch (a+1+m) k):=by
  funext m;change poch (a+((m+1:ℕ):ℚ)) (k+1)-poch (a+m) (k+1)=_
  rw [show a+((m+1:ℕ):ℚ)=a+m+1 by push_cast;ring,poch,
    MellinOddKKBarnesCrossedMoment.first (a+m) k]
  change _=(k+1)*poch (a+1+m) k
  rw [show a+1+m=a+m+1 by ring];ring

theorem iter (a:ℚ) (k s:ℕ) (le:s≤k):
    (fwdDiff (1:ℕ))^[s] (fun m:ℕ=>poch (a+m) k)=
      (k.descFactorial s:ℚ) • (fun m:ℕ=>poch (a+s+m) (k-s)):=by
  induction s with
  | zero=>simp
  | succ s ih=>
    rw [Function.iterate_succ_apply',ih (by omega),fwdDiff_const_smul]
    have step:k-s=(k-(s+1))+1:=by omega
    simp only [step,difference,smul_smul]
    rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub (by omega : s≤k)]
    have e:((k-(s+1):ℕ):ℚ)+1=(k:ℚ)-s:=by rw [Nat.cast_sub le];push_cast;ring
    rw [e,mul_comm (k.descFactorial s:ℚ),Nat.cast_succ]
    congr 2;funext m;congr 1;ring

theorem normalized_difference (f:ℕ→ℚ) (s:ℕ):
    newton₀ f s=(-1:ℚ)^s*(((fwdDiff (1:ℕ))^[s] f) 0)/(s.factorial:ℚ):=by
  unfold newton₀;rw [fwdDiff_iter_eq_sum_shift]
  simp only [nsmul_one,zero_add,zsmul_eq_mul,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast]
  congr 1;rw [mul_sum];apply sum_congr rfl;intro j hj
  simp only [Nat.cast_id];rw [signed s j (by have:=mem_range.mp hj;omega)];ring

theorem other_coordinate (a:ℚ) (k s:ℕ):
    newton₀ (fun m:ℕ=>poch (a+m) k) s=opposite a k s:=by
  by_cases le:s≤k
  · rw [normalized_difference,iter a k s le]
    simp only [Pi.smul_apply,smul_eq_mul,Nat.cast_zero,add_zero,opposite,
      Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
    field_simp <;> ring
  · have hi:k<s:=by omega
    have E:=MellinOddKKNewtonChargeFilter.killed (b:=rising (C a+X) k) (k:=s)
      ((degree (x:=C a+X) ((natDegree_add_le ..).trans (by simp)) k).trans_lt hi)
    simp only [MellinOddKKNewtonChargeFilter.moment,MellinOddKKFusedWardSource.sign,
      evaluated,eval_add,eval_C,eval_X] at E
    simp only [newton₀,E,zero_div,opposite,Nat.choose_eq_zero_of_lt hi,Nat.cast_zero,mul_zero,zero_mul]

#print axioms base_coordinate
#print axioms other_coordinate
end AdS4CFT3.MellinOddKKBarnesNewtonCoordinates
