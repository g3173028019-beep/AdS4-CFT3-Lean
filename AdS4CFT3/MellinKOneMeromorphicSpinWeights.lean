import AdS4CFT3.MellinKOneClosedSpinWeights
import Mathlib.Algebra.Polynomial.Roots
/-!
# What the finite part means below the odd-twist spin bound

After the known kinematic factorials are removed, every fixed
half-power projection is a rational function of the conformal spin.
Its poles are half-integral, not nonnegative integral spins. The same
rational function therefore has a value even where the Lebesgue
inversion diverges. Agreement of *all* admissible physical spins
uniquely fixes the rational continuation. Without the rational-class
restriction this is not an analytic uniqueness theorem for a CFT.
-/
namespace AdS4CFT3.MellinKOneMeromorphicSpinWeights
open Polynomial
open MellinKOneClosedSpinWeights (weight gap halfRow MellinLaw)

def num:ℕ→ℚ | 0=>1 | m+1=>num m*(2*(m:ℚ)+1)^2
noncomputable def den:ℕ→ℚ[X]
  | 0=>3*(2*X+1)
  | m+1=>den m*((2*X+1)^2-C ((2*((m:ℚ)+1))^2))

theorem integer_gap (n m:ℕ):gap n m≠0:=by
  intro E
  rw [gap,sq_sub_sq,mul_eq_zero] at E
  have nn:0≤(n:ℚ):=Nat.cast_nonneg _
  have mm:0≤(m:ℚ):=Nat.cast_nonneg _
  have Q:2*(n:ℚ)+1=2*m:=by rcases E with e|e <;> linarith
  have N:2*n+1=2*m:=by exact_mod_cast Q
  omega

theorem den_nonzero (n m:ℕ):(den m).eval (n:ℚ)≠0:=by
  induction m with
  | zero=>simp [den];positivity
  | succ m ih=>
    simpa only [den,eval_mul,eval_sub,eval_pow,eval_add,eval_ofNat,eval_X,eval_one,eval_C,
      gap,Nat.cast_succ] using mul_ne_zero ih (integer_gap n (m+1))

theorem represent (n m:ℕ):weight n m=num m/(den m).eval (n:ℚ):=by
  induction m with
  | zero=>simp [weight,num,den]
  | succ m ih=>
    simp only [weight,num,den,eval_mul,eval_sub,eval_pow,eval_add,eval_ofNat,eval_X,eval_one,
      eval_C,gap,Nat.cast_succ,ih]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

theorem at_low_spin {S:ℚ→ℕ→ℚ} (L:MellinLaw S) (n m:ℕ):halfRow S n m=weight n m:=by
  induction m with
  | zero=>exact MellinKOneClosedSpinWeights.closed L n 0 (Nat.zero_le _)
  | succ m ih=>rw [weight];apply (eq_div_iff (integer_gap n (m+1))).2
               rw [←ih];linear_combination MellinKOneClosedSpinWeights.radial L n m

/-- A spin lattice of either parity, starting at any finite twist
threshold, has infinitely many distinct nodes over ℚ. -/
theorem infinite_nodes (start:ℕ):Set.Infinite (Set.range fun k:ℕ=>((2*k+start:ℕ):ℚ)):=by
  apply Set.infinite_range_of_injective
  intro a b eqn
  change ((2*a+start:ℕ):ℚ)=((2*b+start:ℕ):ℚ) at eqn
  have h:2*a+start=2*b+start:=by exact_mod_cast eqn
  omega

theorem rational_unique (m start:ℕ) (P Q:ℚ[X])
    (noPoles:∀k,Q.eval ((2*k+start:ℕ):ℚ)≠0)
    (agreement:∀k,P.eval ((2*k+start:ℕ):ℚ)/Q.eval ((2*k+start:ℕ):ℚ)=weight (2*k+start) m):
    P*den m=C (num m)*Q:=by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (infinite_nodes start).mono
  rintro _ ⟨k,rfl⟩
  have E:=agreement k
  rw [represent] at E
  have K:=(div_eq_div_iff (noPoles k) (den_nonzero (2*k+start) m)).mp E
  simpa using K

/-- This still cannot recover a separate low-spin contact term:
uniqueness here concerns the rational extension of this *one* cut. -/
theorem unique_value (m start n:ℕ) (P Q:ℚ[X])
    (noPoles:∀k,Q.eval ((2*k+start:ℕ):ℚ)≠0)
    (agreement:∀k,P.eval ((2*k+start:ℕ):ℚ)/Q.eval ((2*k+start:ℕ):ℚ)=weight (2*k+start) m)
    (finite:Q.eval (n:ℚ)≠0):P.eval (n:ℚ)/Q.eval (n:ℚ)=weight n m:=by
  rw [represent]
  apply (div_eq_div_iff finite (den_nonzero n m)).2
  have E:=congrArg (Polynomial.eval (n:ℚ)) (rational_unique m start P Q noPoles agreement)
  simpa only [eval_mul,eval_C] using E
#print axioms unique_value
end AdS4CFT3.MellinKOneMeromorphicSpinWeights
