import AdS4CFT3.MellinOddKKCompositionQuadrature
import Mathlib.RingTheory.Binomial
import Mathlib.Algebra.Field.NegOnePow
/-!
# Exact ascending Vandermonde for the physical outer Barnes sum

The higher-shell residual Gamma ratio is a finite rising
product. Mathlib's binomial-ring Chu-Vandermonde formula
for negative arguments gives its expansion into the
neighboring positive Gamma shifts without introducing a
new generic rising-factorial definition.
-/
namespace AdS4CFT3.MellinOddRRAllOddRisingVandermonde
open Finset Polynomial
open MellinOddKKCompositionQuadrature (poch)
noncomputable section

theorem eval_poch (x:ℚ) (n:ℕ):poch x n=(ascPochhammer ℚ n).eval x:=by
  induction n with
  | zero=>simp [poch]
  | succ n ih=>rw [poch,ascPochhammer_succ_right,eval_mul,eval_add,eval_X,eval_natCast,ih];ring

theorem multi (x:ℚ) (n:ℕ):Ring.multichoose x n=poch x n/(n.factorial:ℚ):=by
  apply (eq_div_iff (by positivity)).2
  have H:=Ring.factorial_nsmul_multichoose_eq_ascPochhammer x n
  rw [nsmul_eq_mul,ascPochhammer_smeval_eq_eval,←eval_poch] at H
  linear_combination H

theorem neg_choose (x:ℚ) (n:ℕ):
    Ring.choose (-x) n=(-1:ℚ)^n*(poch x n/(n.factorial:ℚ)):=by
  rw [Ring.choose_neg',multi,Units.smul_def,zsmul_eq_mul,Int.cast_negOnePow_natCast]

theorem addition (x y:ℚ) (n:ℕ):
    poch (x+y) n=∑i∈range (n+1),(n.choose i:ℚ)*poch x i*poch y (n-i):=by
  have H:=Ring.add_choose_eq (r:=-x) (s:=-y) n (Commute.all _ _)
  rw [←neg_add,neg_choose,Nat.sum_antidiagonal_eq_sum_range_succ_mk] at H
  simp_rw [neg_choose] at H
  have E:∑i∈range (n+1),(-1:ℚ)^i*(poch x i/(i.factorial:ℚ))*
      ((-1:ℚ)^(n-i)*(poch y (n-i)/((n-i).factorial:ℚ)))=
      ((-1:ℚ)^n/(n.factorial:ℚ))*(∑i∈range (n+1),(n.choose i:ℚ)*poch x i*poch y (n-i)):=by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    have I:i≤n:=by have:=mem_range.mp hi;omega
    have C:((n.choose i:ℕ):ℚ)*(i.factorial:ℚ)*((n-i).factorial:ℚ)=n.factorial:=by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial I
    have S:(-1:ℚ)^n=(-1:ℚ)^i*(-1:ℚ)^(n-i):=by rw [←pow_add,Nat.add_sub_of_le I]
    rw [S]
    field_simp (disch:=positivity)
    linear_combination poch x i*poch y (n-i)*(-C)
  rw [E] at H
  have K:((-1:ℚ)^n/(n.factorial:ℚ))≠0:=by positivity
  apply mul_left_cancel₀ K
  linear_combination H

#print axioms addition
end
end AdS4CFT3.MellinOddRRAllOddRisingVandermonde
