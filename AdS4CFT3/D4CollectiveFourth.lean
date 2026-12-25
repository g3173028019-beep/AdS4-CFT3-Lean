import AdS4CFT3.D4CollectiveSymmetricAnalytic
import AdS4CFT3.D4CollectiveFluxCounts

/-! # Full holomorphic fourth-occupation multiplicity

In the two-column middle weight (two occupied generators in each
polarization), each pair of occupied bivectors is a vector times the
moving hyperplane determinant. After removing the two determinant
factors one obtains an honest tensor in ker(f) ⊗ ker(f) over the same
f. We diagonalize exchange of the two *internal* factors by actual
linear equivalences of section spaces, not by counting tensor products
of global sections. The symmetric and skew constrained fields together
exhaust the mixed weight; adding the two outer weights gives the full
fourth-occupation multiplicity in orbit quantization. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveFourth
open D4CollectiveAnalytic (pairing iota BivectorSections)
open D4GoldstinoLevels (sections)
open D4GoldstinoKoszul (skew pull)
open D4CollectiveSymmetricCore (F unpack pack)
open D4CollectiveSymmetricAnalytic (SymmetricSections)
open DibaryonSections (NZ)

def test (d : ℤ) (x : NZ) : (F → sections d) →ₗ[ℂ] ℂ where
  toFun a := pairing x.1 (fun i => (a i).1 x)
  map_add' a b := D4CollectiveAnalytic.pairing_add _ _ _
  map_smul' c a := D4CollectiveAnalytic.pairing_smul _ _ _

abbrev Tensor (d : ℤ) := F → F → sections d

def Mixed (d : ℤ) : Submodule ℂ (Tensor d) where
  carrier := {t | ∀ (x : NZ) (j : F),
    test d x (fun i => t i j) = 0 ∧ test d x (t j) = 0}
  zero_mem' := fun x j => ⟨(test d x).map_zero, (test d x).map_zero⟩
  add_mem' := by
    intro a b ha hb x j
    change test d x ((fun i => a i j)+(fun i => b i j))=0 ∧ test d x (a j+b j)=0
    simp only [map_add, (ha x j).1, (hb x j).1, (ha x j).2, (hb x j).2, add_zero]
    exact ⟨trivial,trivial⟩
  smul_mem' := by
    intro c a ha x j
    change test d x (c • (fun i=>a i j))=0 ∧ test d x (c • a j)=0
    simp only [map_smul, (ha x j).1, (ha x j).2, smul_zero]
    exact ⟨trivial,trivial⟩

def symData {d : ℤ} (t : Tensor d) : Fin 10 → sections d :=
  pack fun i j => (2:ℂ)⁻¹ • (t i j + t j i)

def altData {d : ℤ} (t : Tensor d) : Fin 6 → sections d :=
  pull fun i j => (2:ℂ)⁻¹ • t i j - (2:ℂ)⁻¹ • t j i

def assemble {d : ℤ} (s : Fin 10 → sections d) (a : Fin 6 → sections d) : Tensor d :=
  fun i j => unpack s i j + skew a i j

theorem sym_at {d : ℤ} (t : Tensor d) (i j : F) :
    unpack (symData t) i j = (2:ℂ)⁻¹ • (t i j + t j i) := by
  let m : Tensor d := fun k l => (2:ℂ)⁻¹ • (t k l+t l k)
  have h (k l : F) : m k l = m l k := by simp [m, add_comm]
  exact congrFun (congrFun (D4CollectiveSymmetricCore.reconstruct m h) i) j

theorem alt_at {d : ℤ} (t : Tensor d) (i j : F) :
    skew (altData t) i j = (2:ℂ)⁻¹ • t i j - (2:ℂ)⁻¹ • t j i :=
  D4GoldstinoKoszul.skew_diff (fun k l => (2:ℂ)⁻¹ • t k l) i j

theorem split_recovers {d : ℤ} (t : Tensor d) : assemble (symData t) (altData t) = t := by
  funext i j
  rw [assemble,sym_at,alt_at]
  module

theorem separate_sym {d : ℤ} (s : Fin 10 → sections d) (a : Fin 6 → sections d) :
    symData (assemble s a) = s := by
  have h : unpack (symData (assemble s a)) = unpack s := by
    funext i j
    rw [sym_at]; simp only [assemble]
    rw [D4CollectiveSymmetricCore.symmetric s j i,
      D4GoldstinoKoszul.skew_alt a j i]
    module
  simpa only [D4CollectiveSymmetricCore.independent] using congrArg pack h

theorem separate_alt {d : ℤ} (s : Fin 10 → sections d) (a : Fin 6 → sections d) :
    altData (assemble s a) = a := by
  have h : skew (altData (assemble s a)) = skew a := by
    funext i j
    rw [alt_at]; simp only [assemble]
    rw [D4CollectiveSymmetricCore.symmetric s j i,
      D4GoldstinoKoszul.skew_alt a j i]
    module
  simpa only [D4GoldstinoKoszul.pull_skew] using congrArg pull h

theorem alt_test (d : ℤ) (x : NZ) (a : Fin 6 → sections d) (j : F) :
    test d x (fun i => skew a i j) = iota x.1 (fun i => (a i).1 x) j := by
  change (∑ i, x.1 i * (skew a i j).1 x) = ∑ i, _
  apply Finset.sum_congr rfl
  intro i _
  fin_cases i <;> fin_cases j <;> rfl

theorem sym_horizontal {d : ℤ} {t : Tensor d} (h : t ∈ Mixed d) :
    symData t ∈ SymmetricSections d := by
  intro x j
  change test d x (fun i => unpack (symData t) i j) = 0
  simp only [sym_at]
  change test d x ((2:ℂ)⁻¹ • ((fun i => t i j)+t j))=0
  rw [map_smul,map_add,(h x j).1,(h x j).2,add_zero,smul_zero]

theorem alt_horizontal {d : ℤ} {t : Tensor d} (h : t ∈ Mixed d) :
    altData t ∈ BivectorSections d := by
  intro x j
  rw [← alt_test]
  simp only [alt_at]
  change test d x ((2:ℂ)⁻¹ • (fun i=>t i j) - (2:ℂ)⁻¹ • t j)=0
  rw [map_sub,map_smul,map_smul,(h x j).1,(h x j).2,smul_zero,sub_zero]

theorem assemble_horizontal {d : ℤ} {s : Fin 10 → sections d} {a : Fin 6 → sections d}
    (hs : s ∈ SymmetricSections d) (ha : a ∈ BivectorSections d) :
    assemble s a ∈ Mixed d := by
  intro x j
  have S : test d x (fun i=>unpack s i j)=0 := hs x j
  have A : test d x (fun i=>skew a i j)=0 := (alt_test d x a j).trans (ha x j)
  constructor
  · change test d x ((fun i=>unpack s i j)+(fun i=>skew a i j))=0
    rw [map_add,S,A,add_zero]
  · have E : (assemble s a j) =
        (fun i=>unpack s i j)-(fun i=>skew a i j) := by
      funext i
      rw [assemble, D4CollectiveSymmetricCore.symmetric s j i, D4GoldstinoKoszul.skew_alt a j i]
      exact (sub_eq_add_neg _ _).symm
    rw [E,map_sub,S,A,sub_zero]

/-- Every constrained mixed holomorphic field splits uniquely. -/
def splitEquiv (d : ℤ) : (SymmetricSections d × BivectorSections d) ≃ₗ[ℂ] Mixed d where
  toFun sa := ⟨assemble sa.1.1 sa.2.1, assemble_horizontal sa.1.2 sa.2.2⟩
  invFun t := (⟨symData t.1, sym_horizontal t.2⟩, ⟨altData t.1, alt_horizontal t.2⟩)
  left_inv sa := Prod.ext (Subtype.ext (separate_sym _ _)) (Subtype.ext (separate_alt _ _))
  right_inv t := Subtype.ext (split_recovers _)
  map_add' u v := by
    apply Subtype.ext; funext i j
    change unpack (fun k => u.1.1 k+v.1.1 k) i j +
        skew (u.2.1+v.2.1) i j = _
    rw [← D4CollectiveSymmetricCore.map₂_unpack (·+·), D4GoldstinoKoszul.skew_add]
    change _ = (unpack u.1.1 i j + skew u.2.1 i j)+(unpack v.1.1 i j + skew v.2.1 i j)
    abel
  map_smul' c u := by
    apply Subtype.ext; funext i j
    change unpack (fun k => c • u.1.1 k) i j + skew (c • u.2.1) i j = _
    rw [← D4CollectiveSymmetricCore.map_unpack (c • ·), D4GoldstinoKoszul.skew_smul,
      ← smul_add]
    rfl

private theorem finiteSections (d : ℤ) : Module.Finite ℂ (sections d) := by
  cases d with
  | ofNat n =>
    letI : Module.Finite ℂ (D4GoldstinoKoszul.H n) := Module.finite_of_finrank_pos (by
      rw [ABJM.four_variable_homogeneous_rank]; exact Nat.choose_pos (by omega))
    exact Module.Finite.equiv (D4CollectiveAnalytic.realize n)
  | negSucc k =>
    have h : sections (Int.negSucc k) = ⊥ := D4GoldstinoLevels.neg_sections (k+1) (by omega)
    exact h ▸ inferInstance

theorem middle_count (d : ℤ) :
    Module.finrank ℂ (Mixed d) = Module.finrank ℂ (SymmetricSections d) +
      Module.finrank ℂ (BivectorSections d) := by
  letI := finiteSections d
  letI : AddCommGroup (SymmetricSections d) := Module.addCommMonoidToAddCommGroup ℂ
  letI : AddCommGroup (BivectorSections d) := Module.addCommMonoidToAddCommGroup ℂ
  rw [← (splitEquiv d).finrank_eq, Module.finrank_prod]

/-- The two extreme weights (3,1),(1,3) plus the whole mixed (2,2)
weight; no unresolved components from other occupations are included. -/
def allFour (N : ℕ) : ℕ :=
  2*Module.finrank ℂ (BivectorSections ((N:ℤ)-2))+
    Module.finrank ℂ (Mixed ((N:ℤ)-2))

theorem exact_four (N : ℕ) :
    2*allFour N = 3*((N-2)*(N-2+1)*(N-2+3)) +
      2*((N-2-1)*(N-2+2)*(N-2+3)) := by
  have b : 2*Module.finrank ℂ (BivectorSections ((N:ℤ)-2)) =
      (N-2)*(N-2+1)*(N-2+3) := D4CollectiveFluxCounts.bivector_rank N 2
  have s : Module.finrank ℂ (SymmetricSections ((N:ℤ)-2)) =
      (N-2-1)*(N-2+2)*(N-2+3) := D4CollectiveSymmetricAnalytic.shifted_rank N 2
  rw [allFour, middle_count, s]
  omega

theorem low_charges : allFour 2 = 0 ∧ allFour 3 = 12 ∧ allFour 4 = 65 := by
  have a := exact_four 2
  have b := exact_four 3
  have c := exact_four 4
  norm_num at a b c
  omega

end AdS4CFT3.D4CollectiveFourth
#print axioms AdS4CFT3.D4CollectiveFourth.splitEquiv
#print axioms AdS4CFT3.D4CollectiveFourth.exact_four
