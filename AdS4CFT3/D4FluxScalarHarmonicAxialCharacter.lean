import AdS4CFT3.D4FluxAxialCharacterDivision
import AdS4CFT3.ABJM

/-! # Actual transverse harmonic polynomials furnish the scalar in the all-spin KK trace

The polynomial entering the all-spin identity is the specialized Weyl
character of [n,0,0,0]. Independently, the space of actual biform harmonics
on C⁴ has a dimension computed by the surjective mixed trace. Here the
two polynomials are identified at every level n: no spectrum-specific
Weyl branching assumption for the harmonic fields is needed. A finite
geometric sum with polynomial coefficients is telescoped exactly, keeping
both ends of the tower. The double cover k=2 and higher k require no
special limiting prescription at the coincident torus eigenvalue. -/
noncomputable section
namespace AdS4CFT3.D4FluxScalarHarmonicAxialCharacter
open Polynomial (C X)
open D4FluxElevenDimensionalKKFields (table primary Label chargeBound)
open D4FluxSpinEightAxialWeyl (P numerator denominator character IsCharacter exponents minor vandermonde)
open D4FluxAxialCharacterDivision (folded high low Dominant)
def mode (n:ℕ):Label:=primary n (table 0)
def biform (n i:ℚ):ℚ:=(n+3)*(i+1)*(i+2)*(n-i+1)*(n-i+2)/12
theorem actual_biform (a b:ℕ):
    (Module.finrank ℂ (ABJM.harmonicBiforms a b):ℚ)=biform (a+b) a := by
  have L:(a+2).choose 3*(b+2).choose 3≤(a+3).choose 3*(b+3).choose 3:=
    Nat.mul_le_mul (Nat.choose_le_choose 3 (by omega)) (Nat.choose_le_choose 3 (by omega))
  rw [ABJM.harmonic_bidegree_dimension,Nat.cast_sub L]
  simp only [Nat.cast_mul,D4FluxAxialCharacterDivision.nat_choose,D4FluxAxialCharacterDivision.comb,biform]
  push_cast;ring
theorem nonneg (n i:ℕ) (H:i≤n):0≤biform n i := by
  have B:(i:ℚ)≤n:=by exact_mod_cast H
  unfold biform;positivity
def series (n:ℕ):P:=∑i∈Finset.range (n+1),C (biform n i)*X^(2*i)
def tail (n i z:ℚ):ℚ:=
  let f:=fun j:ℚ=>biform n (i+j)
  f 0+(f 1-6*f 0)*z+(f 2-6*f 1+15*f 0)*z^2+
  (f 3-6*f 2+15*f 1-20*f 0)*z^3+
  (f 4-6*f 3+15*f 2-20*f 1+15*f 0)*z^4+
  (f 5-6*f 4+15*f 3-20*f 2+15*f 1-6*f 0)*z^5
theorem step (n i z:ℚ):biform n i*(1-z)^6=tail n i z-z*tail n (i+1) z := by
  unfold tail biform;ring
theorem finite_sum (n r:ℕ) (z:ℚ):
    (∑i∈Finset.range r,biform n i*z^i)*(1-z)^6=tail n 0 z-z^r*tail n r z := by
  induction r with
  | zero=>simp
  | succ r ih=>
    rw [Finset.sum_range_succ,add_mul,ih,Nat.cast_succ,pow_succ]
    have A:=step n r z
    linear_combination z^r*A
theorem evaluation (n:ℕ) (z:ℚ):(series n).eval z=∑i∈Finset.range(n+1),biform n i*(z^2)^i := by
  simp [series,Polynomial.eval_finsetSum,pow_mul]
theorem axes (n:ℕ):exponents (mode n)=![(n:ℤ)+6,(n:ℤ)+4,(n:ℤ)+2,n] := by
  funext i;fin_cases i <;>simp [exponents,chargeBound,mode,primary,table,Matrix.cons_val_succ]
theorem ends (n:ℕ):high (mode n)=![n+6,n+5,n+4,n+3] ∧low (mode n)=![0,1,2,3] := by
  constructor <;>funext i <;>fin_cases i <;>simp [high,low,axes,Matrix.cons_val_succ] <;>omega
theorem dominance (n:ℕ):Dominant (mode n):=by simp [Dominant,mode,primary,table]
set_option maxHeartbeats 1200000 in
theorem boundary_polynomial (n:ℕ) (z:ℚ):
    tail n 0 z-z^(n+1)*tail n ((n:ℚ)+1) z=(folded (mode n)).eval z := by
  simp only [folded,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_add,
    Polynomial.eval_pow,Polynomial.eval_X,(ends n).1,(ends n).2,axes,Fin.sum_univ_succ,minor,vandermonde,
    Matrix.cons_val_zero,Matrix.cons_val_succ]
  simp [tail,biform,pow_add];push_cast;ring
theorem physical_character (n:ℕ):series n=character (mode n) := by
  apply D4FluxSpinEightAxialWeyl.unique
  unfold IsCharacter
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_univ.mono;intro z _
  change ((series n)*denominator).eval z=(numerator (mode n)).eval z
  rw [Polynomial.eval_mul,evaluation,D4FluxAxialCharacterDivision.unfold_axis _ (dominance n),Polynomial.eval_comp]
  simp only [denominator,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_X]
  rw [finite_sum,Nat.cast_add,Nat.cast_one,boundary_polynomial]
theorem coefficient (n:ℕ) (i:ℕ) (I:i≤n):(series n).coeff (2*i)=biform n i := by
  rw [series,Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j J N;rw [Polynomial.coeff_C_mul_X_pow,if_neg];omega
  · intro H;have T:=Finset.mem_range.mpr (by omega : i<n+1);contradiction
theorem none (n:ℕ) (q:ℕ) (H:∀i:ℕ,i≤n→2*i≠q):(series n).coeff q=0 := by
  simp only [series,Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero;intro i I
  rw [Polynomial.coeff_C_mul_X_pow,if_neg];have J:=Finset.mem_range.mp I
  have G:=H i (by omega);omega
theorem actual_character_coefficient (a b:ℕ):
    (character (mode (a+b))).coeff (2*a)=(Module.finrank ℂ (ABJM.harmonicBiforms a b):ℚ) := by
  rw [←physical_character,coefficient (a+b) a (by omega),actual_biform,Nat.cast_add]
end AdS4CFT3.D4FluxScalarHarmonicAxialCharacter
#print axioms AdS4CFT3.D4FluxScalarHarmonicAxialCharacter.physical_character
#print axioms AdS4CFT3.D4FluxScalarHarmonicAxialCharacter.actual_character_coefficient
