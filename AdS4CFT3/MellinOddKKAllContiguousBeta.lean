import AdS4CFT3.MellinOddKKContiguousTerminatingBeta
import Mathlib.Data.Nat.Choose.Sum
/-!
# Arbitrary integral shift of the terminating physical radial beta contraction

A fixed finite companion shift of the true radial sum can be
eliminated by a single binomial sum of balanced tails. The formula
holds for every shift, including shifts longer than the original
terminating degree (the actual falling factorial then vanishes).
No convergence or nonzero denominator assumption is needed for
this finite contiguous identity over the rational field.
-/
namespace AdS4CFT3.MellinOddKKAllContiguousBeta
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKContiguousTerminatingBeta (series shift first)
noncomputable section

def factor (u c f:ℚ) (n t:ℕ):ℚ:=
  (n.descFactorial t:ℚ)*poch u t/(poch c t*poch f t)

theorem factor_zero (u c f:ℚ) (n:ℕ):factor u c f n 0=1:=by
  simp [factor,poch]

theorem factor_step (u c f:ℚ) (n t:ℕ):
    factor u c f (n+1) (t+1)=
      ((n+1:ℕ):ℚ)*u/(c*f)*factor (u+1) (c+1) (f+1) n t:=by
  unfold factor
  rw [Nat.succ_descFactorial_succ,first,first,first]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem above (u c f:ℚ) (n t:ℕ) (H:n<t):factor u c f n t=0:=by
  simp [factor,Nat.descFactorial_eq_zero_iff_lt.mpr H]

theorem exact_shift (u b c f:ℚ) (n h:ℕ):
    series u (b-(h:ℚ)) c f n=
      ∑t∈range (h+1),(h.choose t:ℚ)*factor u c f n t*
        series (u+t) b (c+t) (f+t) (n-t):=by
  induction h generalizing u c f n with
  | zero=>simp [factor_zero]
  | succ h IH=>
    cases n with
    | zero=>
      rw [sum_range_succ']
      have E:(∑i∈range (h+1),((h+1).choose (i+1):ℚ)*factor u c f 0 (i+1)*
          series (u+(i+1:ℕ)) b (c+(i+1:ℕ)) (f+(i+1:ℕ)) (0-(i+1)))=0:=by
        apply sum_eq_zero;intro i _
        rw [above u c f 0 (i+1) (by omega)];ring
      rw [E]
      simp [series,poch,factor_zero]
    | succ n=>
      rw [show b-((h+1:ℕ):ℚ)=b-h-1 by push_cast;ring,shift,
        IH u c f (n+1),IH (u+1) (c+1) (f+1) n]
      symm
      let T (t:ℕ):ℚ:=factor u c f (n+1) t*series (u+t) b (c+t) (f+t) (n+1-t)
      simp_rw [mul_assoc]
      change (∑t∈range (h+2),((h+1).choose t:ℚ)*T t)=_
      rw [Finset.sum_choose_succ_mul (fun t _=>T t) h]
      congr 1
      rw [mul_sum]
      apply sum_congr rfl
      intro t ht
      unfold T
      rw [factor_step]
      rw [show n+1-(t+1)=n-t by omega]
      push_cast
      rw [show u+((t:ℚ)+1)=u+1+t by ring,
        show c+((t:ℚ)+1)=c+1+t by ring,
        show f+((t:ℚ)+1)=f+1+t by ring]
      ring

#print axioms exact_shift
end
end AdS4CFT3.MellinOddKKAllContiguousBeta
