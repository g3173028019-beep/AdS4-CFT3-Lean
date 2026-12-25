import AdS4CFT3.D4CollectiveSymmetricCore
import Mathlib.Data.Sym.Card
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! # Hilbert multiplicity of the symmetric horizontal tensor

The correction term in the global rank is the dimension of all
four-component normal polynomials, because the Hessian-corrected
Euler homotopy proves *surjectivity*. Merely subtracting the number
of formal constraints would be unjustified. We keep the d=0 rank
separate. Positive degree one is particularly instructive: the map
is an isomorphism and the kernel still vanishes. The first symmetric
multiplet appears in homogeneous degree two, with twenty amplitudes.
-/

noncomputable section
namespace AdS4CFT3.D4CollectiveSymmetricMultiplicity
open MvPolynomial
open D4CollectiveSymmetricCore (H contraction)

/-- Basis cardinality for every projective ambient dimension, used at
r=3 for the actual dual CP³ moduli. -/
theorem polynomial_rank (r d : ℕ) :
    Module.finrank ℂ (homogeneousSubmodule (Fin (r+1)) ℂ d) = (d+r).choose r := by
  classical
  let S := {e : Fin (r+1) →₀ ℕ | e.degree = d}
  let s : Sym (Fin (r+1)) d ≃ S := Sym.equivNatSum (Fin (r+1)) d
  letI : Fintype S := Fintype.ofEquiv (Sym (Fin (r+1)) d) s
  rw [homogeneousSubmodule_eq_finsupp_supported]
  change Module.finrank ℂ (restrictSupport ℂ S) = _
  rw [Module.finrank_eq_card_basis (basisRestrictSupport ℂ S), ← Fintype.card_congr s,
    Sym.card_sym_eq_choose]
  simp only [Fintype.card_fin]
  rw [show r+1+d-1 = d+r by omega]
  simpa using (Nat.choose_symm (n:=d+r) (k:=d) (by omega)).symm

local instance finite (d : ℕ) : Module.Finite ℂ (H d) :=
  Module.finite_of_finrank_pos (by
    rw [polynomial_rank 3 d]
    exact Nat.choose_pos (by omega))

def multiplicity (d : ℕ) : ℕ := Module.finrank ℂ (LinearMap.ker (contraction d))

theorem constraint_rank {d : ℕ} (h : 0 < d) :
    4 * (d+4).choose 3 + multiplicity d = 10 * (d+3).choose 3 := by
  have r := (contraction d).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (D4CollectiveSymmetricCore.onto h), finrank_top] at r
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at r
  simp only [H, polynomial_rank 3] at r
  exact r

private theorem cubic (k : ℕ) : 6 * (k+3).choose 3 = (k+1)*(k+2)*(k+3) := by
  have e := Nat.ascFactorial_eq_factorial_mul_choose k 3
  simpa [Nat.ascFactorial, Nat.factorial, mul_assoc, mul_comm, mul_left_comm] using e.symm

theorem rank (d : ℕ) : multiplicity d = (d-1)*(d+2)*(d+3) := by
  cases d with
  | zero =>
    rw [multiplicity, D4CollectiveSymmetricCore.degree_zero, finrank_bot]
  | succ k =>
    have a := cubic (k+1)
    have b := cubic (k+2)
    have r := constraint_rank (d:=k+1) (by omega)
    simp only [Nat.add_sub_cancel] 
    ring_nf at a b r ⊢
    omega

theorem first_shells :
    multiplicity 0 = 0 ∧ multiplicity 1 = 0 ∧ multiplicity 2 = 20 ∧
      multiplicity 3 = 60 ∧ multiplicity 4 = 126 := by
  simp [rank]

theorem excitation_gap (d : ℕ) :
    0 < multiplicity d ↔ 2 ≤ d := by
  rw [rank]
  constructor
  · intro h; by_contra! k
    have : d-1=0 := by omega
    simp [this] at h
  · intro h
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)

/-- For two vector-type exterior occupations in each spin column the
net holomorphic degree is N−2, so even nonnegative N−2 is not enough:
the symmetric sector requires N≥4. -/
theorem symmetric_occupancy_threshold (N : ℕ) :
    0 < multiplicity (N-2) ↔ 4 ≤ N := by
  rw [excitation_gap]
  omega

end AdS4CFT3.D4CollectiveSymmetricMultiplicity
#print axioms AdS4CFT3.D4CollectiveSymmetricMultiplicity.rank
#print axioms AdS4CFT3.D4CollectiveSymmetricMultiplicity.symmetric_occupancy_threshold
