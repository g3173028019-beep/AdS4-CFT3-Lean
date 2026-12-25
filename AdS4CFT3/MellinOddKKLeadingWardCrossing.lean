import AdS4CFT3.MellinOddKKLeadingBarnesSource
import Mathlib.Data.Nat.Choose.Sum
/-!
# All angular orders of exact crossing for the raw threshold Ward source

Each finite triangular reflection matrix squares to the identity.
This is a source identity at any charge, including the rational
continuation: it is not deduced by assuming a spin spectrum. In the
product of the two crossed Barnes kernels the complete Pochhammer
factor is independent of the intermediate order. Only the alternating
binomial sum remains.
-/
namespace AdS4CFT3.MellinOddKKLeadingWardCrossing
open Finset
open MellinOddKKChargeReadout (source₀ a₀)
open MellinOddKKLeadingBarnesSource (reflect symmetric incoming)
open MellinOddKKCompositionQuadrature (poch)

def w (a:ℚ) (n k:ℕ):ℚ:=(-1)^k*poch (a+k) (n-k)/((n-k).factorial:ℚ)

theorem chain (a:ℚ) (i j:ℕ):poch a (i+j)=poch a i*poch (a+i) j:=by
  induction j with
  | zero=>simp [poch]
  | succ j h=>rw [←Nat.add_assoc,poch,h,poch];push_cast;ring

theorem product (a:ℚ) (k m i:ℕ) (hi:i≤m):
    w a (k+m) (k+i)*w a (k+i) k=
      (poch (a+k) m/(m.factorial:ℚ))*((-1)^i*(m.choose i:ℚ)):=by
  have S:(-1:ℚ)^(k+i)*(-1)^k=(-1)^i:=by
    rw [pow_add];calc
      _=((-1:ℚ)^k*(-1)^k)*(-1)^i:=by ring
      _=_:=by rw [←mul_pow];norm_num
  have P:poch (a+k) m=poch (a+k) i*poch (a+k+i) (m-i):=by
    simpa only [Nat.add_sub_of_le hi] using chain (a+k) i (m-i)
  unfold w
  simp only [Nat.add_sub_add_left,Nat.add_sub_cancel_left,Nat.cast_add]
  rw [Nat.cast_choose ℚ hi]
  calc
    _=((-1:ℚ)^(k+i)*(-1)^k)*(poch (a+k) i*poch (a+k+i) (m-i))/
        ((i.factorial:ℚ)*((m-i).factorial:ℚ)):=by
      rw [add_assoc a];ring
    _=_:=by rw [S,←P];field_simp (disch:=positivity) <;> ring

theorem column (a:ℚ) (k m:ℕ):
    (∑i∈range (m+1),w a (k+m) (k+i)*w a (k+i) k)=if m=0 then 1 else 0:=by
  have E:=sum_congr (s₁:=range (m+1)) rfl (fun i hi=>product a k m i (by have:=mem_range.mp hi;omega))
  rw [E,←mul_sum]
  cases m with
  | zero=>norm_num [poch]
  | succ m=>
    have Z:(∑i∈range (m+1+1),(-1:ℚ)^i*((m+1).choose i:ℚ))=0:=by
      exact_mod_cast Int.alternating_sum_range_choose_of_ne (Nat.succ_ne_zero m)
    rw [Z,mul_zero];simp

theorem extend (a:ℚ) (g:ℕ→ℚ) {m n:ℕ} (le:m≤n):
    reflect a g m=∑k∈range (n+1),if k≤m then w a m k*g k else 0:=by
  unfold reflect
  conv_rhs => rw [show n+1=(m+1)+(n-m) by omega,sum_range_add]
  have T:(∑j∈range (n-m),if m+1+j≤m then w a m (m+1+j)*g (m+1+j) else 0)=0:=by
    apply sum_eq_zero;intro j _;rw [if_neg (by omega)]
  rw [T,add_zero]
  apply sum_congr rfl;intro k hk
  rw [if_pos (by have:=mem_range.mp hk;omega)];rfl

theorem lower {k n:ℕ} (kn:k≤n) (F:ℕ→ℚ):
    (∑i∈range (n+1),if k ≤ i then F i else 0)=∑j∈range (n-k+1),F (k+j):=by
  rw [show n+1=k+(n-k+1) by omega,sum_range_add]
  have Z:(∑i∈range k,if k ≤ i then F i else 0)=0:=by
    apply sum_eq_zero;intro i hi;rw [if_neg (not_le.mpr (mem_range.mp hi))]
  rw [Z,zero_add]
  apply sum_congr rfl;intro j _;rw [if_pos (by omega)]

theorem involution (a:ℚ) (g:ℕ→ℚ) (n:ℕ):reflect a (reflect a g) n=g n:=by
  change (∑i∈range (n+1),w a n i*reflect a g i)=g n
  have row (i:ℕ) (hi:i∈range (n+1)):w a n i*reflect a g i=
      ∑k∈range (n+1),if k ≤ i then (w a n i*w a i k)*g k else 0:=by
    rw [extend a g (n:=n) (by have:=mem_range.mp hi;omega),mul_sum]
    apply sum_congr rfl;intro k _;split_ifs <;> ring
  rw [sum_congr rfl row,sum_comm]
  have col (k:ℕ) (hk:k∈range (n+1)):
      (∑i∈range (n+1),if k ≤ i then (w a n i*w a i k)*g k else 0)=if k=n then g n else 0:=by
    have kn:k≤n:=by have:=mem_range.mp hk;omega
    rw [lower kn,←sum_mul]
    have E:=column a k (n-k)
    rw [Nat.add_sub_of_le kn] at E
    rw [E]
    by_cases eq:k=n
    · simp [eq]
    · simp [eq,show n-k≠0 by omega]
  rw [sum_congr rfl col]
  simp
theorem full_crossing (p:ℚ) (n:ℕ):reflect (a₀ p) (source₀ p 0) n=source₀ p 0 n:=by
  rw [MellinOddKKLeadingBarnesSource.original]
  unfold symmetric
  change (∑k∈range (n+1),w _ n k*((reflect _ _ k+incoming _ _ k)/2))=_
  simp only [mul_div_assoc',mul_add]
  rw [←sum_div,sum_add_distrib]
  change (reflect _ (reflect _ _) n+reflect _ _ n)/2=_
  rw [involution];ring
#print axioms full_crossing
end AdS4CFT3.MellinOddKKLeadingWardCrossing
