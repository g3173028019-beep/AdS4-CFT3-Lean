import AdS4CFT3.D4FluxHalfBPSRadialLaguerre
import Mathlib.Algebra.Polynomial.Taylor

/-! # Exact orthogonality and norm of all regular ABJM radial orbitals

With x=r² the elementary oscillator moments are (∫₀∞e⁻ˣxᵈdx)=d!.
We compute the *entire* Gram matrix of the radial Laguerre polynomials
from those positive moments. The finite-difference identity behind the
cancellations is derived by extracting an actual polynomial coefficient;
there is no invocation of formal “orthogonal orbitals” to normalize
the filled Fermi state. Physical radial measure r dr supplies an
additional factor 1/2. -/
noncomputable section
namespace AdS4CFT3.D4FluxHalfBPSLaguerreGram
open Polynomial (C X)
open D4FluxHalfBPSRadialLaguerre (P coeff poly)
def mono (n a:ℕ):ℝ:=∑i∈Finset.range (n+1),coeff n i*(a+i).factorial
def gram (n m:ℕ):ℝ:=∑j∈Finset.range (m+1),coeff m j*mono n j
theorem binomial_transform (n a:ℕ):
    (∑i∈Finset.range (n+1),C ((-1:ℝ)^i*n.choose i)*(X+1)^(a+i):P)=
      C ((-1:ℝ)^n)*(X^n*(X+1)^a) := by
  have E:((-X)^n:P)=∑i∈Finset.range (n+1),(-(X+1))^i*(n.choose i:P):=by
    rw [show (-X:P)=(-(X+1))+1 by ring,add_pow];simp
  calc
    _=(X+1)^a*∑i∈Finset.range (n+1),(-(X+1))^i*(n.choose i:P):=by
      rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _
      rw [show (-(X+1):P)^i=(-1:P)^i*(X+1)^i by rw [←mul_pow,neg_one_mul]]
      simp only [pow_add,map_mul,map_pow,map_neg,map_one,map_natCast];ring
    _=_:=by rw [←E,show (-X:P)^n=(-1:P)^n*X^n by rw [←mul_pow,neg_one_mul]]
            simp only [map_pow,map_neg,map_one];ring
theorem choose_difference (n a:ℕ):
    (∑i∈Finset.range (n+1),(-1:ℝ)^i*n.choose i*(a+i).choose a)=(-1:ℝ)^n*a.choose n := by
  have E:=congrArg (fun p:P=>p.coeff a) (binomial_transform n a)
  simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,Polynomial.coeff_X_add_one_pow,
    Polynomial.coeff_X_pow_mul'] at E
  by_cases h:n≤a
  · rw [if_pos h,Nat.choose_symm h] at E;exact E
  · rw [if_neg h] at E;simpa [Nat.choose_eq_zero_of_lt (by omega:a<n)] using E
theorem factorial_weight (n i a:ℕ):
    coeff n i*(a+i).factorial=(a.factorial:ℝ)*((-1:ℝ)^i*n.choose i*(a+i).choose a) := by
  have F:i.factorial≠0:=Nat.factorial_ne_zero i
  have T:=congrArg (fun t:ℕ=>(t:ℝ)) (Nat.add_choose_mul_factorial_mul_factorial i a)
  simp only [Nat.cast_mul,add_comm i a] at T
  rw [coeff,←T];field_simp <;>ring
theorem monomial_value (n a:ℕ):mono n a=(a.factorial:ℝ)*((-1:ℝ)^n*a.choose n) := by
  unfold mono;simp only [factorial_weight,←Finset.mul_sum,choose_difference]
theorem symmetry (n m:ℕ):gram n m=gram m n := by
  unfold gram mono;simp_rw [Finset.mul_sum];rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _
  rw [Nat.add_comm j i];ring
theorem below (n m:ℕ) (h:m<n):gram n m=0 := by
  unfold gram;apply Finset.sum_eq_zero;intro j J;have G:=Finset.mem_range.mp J
  simp [monomial_value,Nat.choose_eq_zero_of_lt (by omega : j<n)]
theorem norm (n:ℕ):gram n n=1 := by
  unfold gram;rw [Finset.sum_eq_single n]
  · have F:(n.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
    have S:((-1:ℝ)^n)^2=1:=by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
    simp only [coeff,monomial_value,Nat.choose_self,Nat.cast_one,mul_one]
    field_simp [F] <;>linear_combination S
  · intro j J N;have G:=Finset.mem_range.mp J;simp [monomial_value,Nat.choose_eq_zero_of_lt (by omega:j<n)]
  · intro H;exact False.elim (H (Finset.mem_range.mpr (Nat.lt_succ_self n)))
theorem orthonormal (n m:ℕ):gram n m=if n=m then 1 else 0 := by
  rcases lt_trichotomy n m with H|H|H
  · rw [if_neg H.ne,symmetry,below m n H]
  · subst m;rw [norm,if_pos rfl]
  · rw [if_neg H.ne',below n m H]
end AdS4CFT3.D4FluxHalfBPSLaguerreGram
#print axioms AdS4CFT3.D4FluxHalfBPSLaguerreGram.orthonormal
