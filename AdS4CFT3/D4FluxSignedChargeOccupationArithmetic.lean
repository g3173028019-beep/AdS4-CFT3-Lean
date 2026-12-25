import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Int.NatAbs
import Mathlib.Tactic.Ring

/-! # Independent arithmetic of signed, positive-degree letter collections

For integer charges divisible by k≥2 and positive costly
letters satisfying n≥max(2,|q|), the sharp charge-sensitive
size budget follows by an elementary estimate and the integer
triangle inequality. This file has only Mathlib dependencies.
It is available for any existing concrete letter space whose
actual degree and charge maps meet those hypotheses.
-/
namespace AdS4CFT3.D4FluxSignedChargeOccupationArithmetic

theorem single_budget {k n:ℕ} {q:ℤ} (hk:2≤k) (hn:2≤n)
    (hqn:q.natAbs≤n) (hdiv:(k:ℤ)∣q):
    2*k+(k-2)*q.natAbs≤k*n:=by
  by_cases hz:q=0
  · rw [hz,Int.natAbs_zero,mul_zero,add_zero,Nat.mul_comm 2 k]
    exact Nat.mul_le_mul_left _ hn
  · obtain ⟨m,hm⟩:=hdiv
    have M:1≤Int.natAbs m:=by
      have H:m≠0:=by intro E;apply hz;rw [hm,E,mul_zero]
      exact Nat.pos_of_ne_zero (by simpa using H)
    have K:k≤q.natAbs:=by
      rw [hm,Int.natAbs_mul,Int.natAbs_natCast]
      simpa using Nat.mul_le_mul_left k M
    calc
      _≤2*q.natAbs+(k-2)*q.natAbs:=
        Nat.add_le_add_right (Nat.mul_le_mul_left 2 K) _
      _=(2+(k-2))*q.natAbs:=by rw [Nat.add_mul]
      _=k*q.natAbs:=by rw [show 2+(k-2)=k by omega]
      _≤k*n:=Nat.mul_le_mul_left k hqn

theorem multiset_budget {X:Type*} (k:ℕ) (hk:2≤k)
    (d:X→ℕ) (q:X→ℤ) (N:∀x,2≤d x) (A:∀x,(q x).natAbs≤d x) (K:∀x,(k:ℤ)∣q x)
    (s:Multiset X):
    2*k*s.card+(k-2)*(s.map q).sum.natAbs≤k*(s.map d).sum:=by
  induction s using Multiset.induction_on with
  | empty=>simp
  | cons x s IH=>
    have H:=single_budget hk (N x) (A x) (K x)
    rw [Multiset.card_cons,Multiset.map_cons,Multiset.sum_cons,Multiset.map_cons,Multiset.sum_cons]
    calc
      _≤2*k*(s.card+1)+(k-2)*((q x).natAbs+(s.map q).sum.natAbs):=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (Int.natAbs_add_le _ _)) _
      _=(2*k+(k-2)*(q x).natAbs)+(2*k*s.card+(k-2)*(s.map q).sum.natAbs):=by ring
      _≤k*d x+k*(s.map d).sum:=Nat.add_le_add H IH
      _=k*(d x+(s.map d).sum):=by rw [Nat.mul_add]

theorem gno_budget {k D L:ℕ} {M:ℤ} (hk:2≤k)
    (H:2*k*L+(k-2)*((k:ℤ)*M).natAbs≤k*D):
    2*L+(k-2)*M.natAbs≤D:=by
  rw [Int.natAbs_mul,Int.natAbs_natCast] at H
  have E:k*(2*L+(k-2)*M.natAbs)≤k*D:=by
    convert H using 1 <;>ring
  exact Nat.le_of_mul_le_mul_left E (by omega)

end AdS4CFT3.D4FluxSignedChargeOccupationArithmetic
#print axioms AdS4CFT3.D4FluxSignedChargeOccupationArithmetic.multiset_budget
#print axioms AdS4CFT3.D4FluxSignedChargeOccupationArithmetic.gno_budget
