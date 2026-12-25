import AdS4CFT3.MellinOddKKReciprocalNewton
/-!
# Exact rational Newton source with arbitrary rising numerator

After applying the closed collinear dual to one bare-source
summand, its rising numerator has degree equal to the spin.
Subtracting the value at the denominator zero leaves a polynomial
of smaller degree after exact division. Its Newton difference
vanishes. The only surviving source datum is the numerator value
at the simple pole, times the proved reciprocal difference.
-/
namespace AdS4CFT3.MellinOddKKRationalNewtonSource
open Finset Polynomial
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKReciprocalNewton (reciprocal)
open MellinOddKKFusedWardSource (sign)
noncomputable section

def quotient (B c:ℚ):ℕ→ℚ[X]
  | 0=>0
  | n+1=>(X+C (B+n))*quotient B c n+C (poch (B-c) n)

theorem order (B c:ℚ) (n:ℕ):(quotient B c (n+1)).natDegree≤n:=by
  induction n with
  | zero=>simp [quotient]
  | succ n ih=>
    rw [quotient]
    apply (natDegree_add_le ..).trans
    apply max_le
    · apply (natDegree_mul_le ..).trans
      have L:(X+C (B+((n+1:ℕ):ℚ))).natDegree≤1:=(natDegree_add_le ..).trans (by simp)
      omega
    · simp

theorem division (B c x:ℚ) (n:ℕ):
    poch (B+x) n=(x+c)*(quotient B c n).eval x+poch (B-c) n:=by
  induction n with
  | zero=>simp [poch,quotient]
  | succ n ih=>
    simp only [quotient,eval_add,eval_mul,eval_X,eval_C,poch]
    rw [show poch (B+x) n=(x+c)*(quotient B c n).eval x+poch (B-c) n from ih]
    ring

theorem cancelled (B c:ℚ) (n:ℕ):
    ∑m∈range (n+1),(-1:ℚ)^m*(n.choose m:ℚ)*(quotient B c n).eval (m:ℚ)=0:=by
  cases n with
  | zero=>simp [quotient]
  | succ n=>
    have H:=MellinOddKKNewtonChargeFilter.killed (b:=quotient B c (n+1))
      (k:=n+1) (lt_of_le_of_lt (order B c n) (Nat.lt_succ_self n))
    simpa only [MellinOddKKNewtonChargeFilter.moment,sign] using H

theorem original {c:ℚ} (hc:0<c) (B:ℚ) (n:ℕ):
    ∑m∈range (n+1),(-1:ℚ)^m*(n.choose m:ℚ)*poch (B+m) n/(c+m)=
      poch (B-c) n*(n.factorial:ℚ)/poch c (n+1):=by
  calc
    _=(∑m∈range (n+1),(-1:ℚ)^m*(n.choose m:ℚ)*(quotient B c n).eval (m:ℚ))+
        poch (B-c) n*(∑m∈range (n+1),(-1:ℚ)^m*(n.choose m:ℚ)/(c+m)):=by
      rw [mul_sum,←sum_add_distrib];apply sum_congr rfl;intro m hm
      rw [division B c (m:ℚ) n]
      have h:(c+(m:ℚ))≠0:=by positivity
      field_simp [h] <;> ring
    _=_:=by rw [cancelled,zero_add,reciprocal hc];ring

#print axioms original
end
end AdS4CFT3.MellinOddKKRationalNewtonSource
