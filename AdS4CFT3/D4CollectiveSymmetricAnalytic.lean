import AdS4CFT3.D4CollectiveAnalytic
import AdS4CFT3.D4CollectiveSymmetricMultiplicity

/-! # Holomorphic symmetric tensor channel on dual CP³

The polarizations of the (2,2) occupancy carry two copies of ker(f)
rather than independent triples over all frames. Identify the symmetric
piece with the homogeneous contraction kernel. The converse is essential:
global holomorphic sections need not be *postulated* algebraic. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveSymmetricAnalytic
open DibaryonSections (NZ)
open D4GoldstinoLevels (sections)
open D4CollectiveAnalytic (pairing realizeSlots)
open D4CollectiveSymmetricCore (F H unpack contraction)

def SymmetricSections (d : ℤ) : Submodule ℂ (Fin 10 → sections d) where
  carrier := {a | ∀ (x : NZ) (j : F), pairing x.1 (fun i => (unpack a i j).1 x) = 0}
  zero_mem' := by
    intro x j
    have h (i : F) : (unpack (0 : Fin 10 → sections d) i j).1 x = 0 := by
      fin_cases i <;> fin_cases j <;> rfl
    simp [pairing, h]
  add_mem' := by
    intro a b ha hb x j
    change pairing x.1 (fun i => (unpack (fun k => a k + b k) i j).1 x) = 0
    simp only [← D4CollectiveSymmetricCore.map₂_unpack (·+·)]
    change pairing x.1 ((fun i=>(unpack a i j).1 x)+(fun i=>(unpack b i j).1 x))=0
    rw [D4CollectiveAnalytic.pairing_add, ha, hb, add_zero]
  smul_mem' := by
    intro c a ha x j
    change pairing x.1 (fun i => (unpack (fun k => c • a k) i j).1 x) = 0
    simp only [← D4CollectiveSymmetricCore.map_unpack (c • ·)]
    change pairing x.1 (c • fun i => (unpack a i j).1 x) = 0
    rw [D4CollectiveAnalytic.pairing_smul, ha, mul_zero]

theorem polynomial_value (n : ℕ) (a : Fin 10 → H n) (j : F) (x : NZ) :
    MvPolynomial.eval x.1 (contraction n a j).1 =
      pairing x.1 (fun i => (unpack (realizeSlots 10 n a) i j).1 x) := by
  change MvPolynomial.eval x.1 (∑ i : F, MvPolynomial.X i * (unpack a i j).1) = _
  simp only [map_sum, map_mul, MvPolynomial.eval_X, pairing]
  apply Finset.sum_congr rfl
  intro i _
  fin_cases i <;> fin_cases j <;> rfl

theorem membership (n : ℕ) (a : Fin 10 → H n) :
    realizeSlots 10 n a ∈ SymmetricSections n ↔ a ∈ LinearMap.ker (contraction n) := by
  change (∀ (x : NZ) (j : F), pairing x.1 (fun i => (unpack (realizeSlots 10 n a) i j).1 x) = 0) ↔ contraction n a = 0
  constructor
  · intro h; funext j
    exact (D4CollectiveAnalytic.zero_iff_vanish _ _).2
      fun x => (polynomial_value n a j x).trans (h x j)
  · intro h x j
    rw [← polynomial_value, h]
    exact map_zero _

def equivalence (n : ℕ) : LinearMap.ker (contraction n) ≃ₗ[ℂ] SymmetricSections n :=
  D4CollectiveAnalytic.restrictEquiv (realizeSlots 10 n) _ _ (membership n)

theorem signed_negative (k : ℕ) (hk : 0 < k) :
    Subsingleton (SymmetricSections (-(k:ℤ))) := by
  refine ⟨?_⟩
  intro a b
  apply Subtype.ext
  funext i
  have z (u : sections (-(k:ℤ))) : (u.1 : NZ → ℂ) = 0 :=
    (eq_bot_iff.mp (D4GoldstinoLevels.neg_sections k hk)) u.2
  exact Subtype.ext ((z _).trans (z _).symm)

theorem positive_rank (n : ℕ) :
    Module.finrank ℂ (SymmetricSections n) = (n-1)*(n+2)*(n+3) :=
  (equivalence n).finrank_eq ▸ D4CollectiveSymmetricMultiplicity.rank n

theorem shifted_rank (N r : ℕ) :
    Module.finrank ℂ (SymmetricSections ((N:ℤ)-r)) =
      (N-r-1)*(N-r+2)*(N-r+3) := by
  by_cases h : r ≤ N
  · rw [show (N:ℤ)-r = ((N-r:ℕ):ℤ) by omega]
    exact positive_rank _
  · have e : (N:ℤ)-r = -((r-N:ℕ):ℤ) := by omega
    rw [e, show N-r=0 by omega]
    letI := signed_negative (r-N) (by omega)
    simp [Submodule.eq_bot_of_subsingleton]

theorem first_symmetric (N : ℕ) :
    0 < Module.finrank ℂ (SymmetricSections ((N:ℤ)-2)) ↔ 4 ≤ N := by
  have h : Module.finrank ℂ (SymmetricSections ((N:ℤ)-2)) =
      (N-2-1)*(N-2+2)*(N-2+3) := shifted_rank N 2
  rw [h, ← D4CollectiveSymmetricMultiplicity.rank,
    D4CollectiveSymmetricMultiplicity.symmetric_occupancy_threshold]

end AdS4CFT3.D4CollectiveSymmetricAnalytic
#print axioms AdS4CFT3.D4CollectiveSymmetricAnalytic.shifted_rank
#print axioms AdS4CFT3.D4CollectiveSymmetricAnalytic.first_symmetric
