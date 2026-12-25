import AdS4CFT3.D4GoldstinoKoszul

/-! # Holomorphic collective one-particle states of the D4

The local positive-`κ` spinors enter as two independent copies of
`Λ² ker f` over a nonzero defining covector `f` of a hyperplane in ℂ⁴.
A rank formula for a polynomial Koszul map by itself does not identify
the Hilbert space after holomorphic polarization: a priori a section is
holomorphic only on the *punctured* space of frames, and the moving
hyperplane is a pointwise, not merely a formal, constraint. We show the
pointwise constraint is precisely the polynomial kernel under the actual
punctured-frame equivalence. The one-vector analogue is needed for the
two-particle equal-spin and the five-particle sectors.

This is a collective-coordinate calculation in the holomorphic
polarization. It is not a statement that all Fock multiplets survive
interactions (or that the whole D4 Hilbert space is an exterior algebra).
-/

noncomputable section
namespace AdS4CFT3.D4CollectiveAnalytic

open MvPolynomial DibaryonSections
open D4GoldstinoKoszul (H one two skew)
open D4GoldstinoLevels (sections signed)

/-- Exterior contraction by the moving hyperplane normal.  Slots in
`b` are the oriented Plücker coordinate pairs (01,02,03,12,13,23). -/
def iota (f : C4) (b : Fin 6 → ℂ) (j : Fin 4) : ℂ :=
  ∑ i, f i * skew b i j

/-- Normal component of an ambient vector. -/
def pairing (f u : C4) : ℂ := ∑ i, f i * u i

theorem iota_linear_add (f : C4) (a b : Fin 6 → ℂ) (j : Fin 4) :
    iota f (a + b) j = iota f a j + iota f b j := by
  simp only [iota, D4GoldstinoKoszul.skew_add, mul_add, Finset.sum_add_distrib]

theorem iota_linear_smul (f : C4) (a : Fin 6 → ℂ) (c : ℂ) (j : Fin 4) :
    iota f (c • a) j = c * iota f a j := by
  simp only [iota, D4GoldstinoKoszul.skew_smul, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem pairing_add (f v w : C4) :
    pairing f (v + w) = pairing f v + pairing f w := by
  simp [pairing, mul_add, Finset.sum_add_distrib]

theorem pairing_smul (f v : C4) (c : ℂ) :
    pairing f (c • v) = c * pairing f v := by
  simp [pairing, Finset.mul_sum, mul_left_comm]

/-- Every component is an honest holomorphic section of O(d), with the
O(d) law imposed before the tangency constraint. Negative d is allowed. -/
def TangentSections (d : ℤ) : Submodule ℂ (Fin 4 → sections d) where
  carrier := {a | ∀ x : NZ, pairing x.1 (fun i => (a i).1 x) = 0}
  zero_mem' := by intro x; simp [pairing]
  add_mem' := by
    intro a b ha hb x
    change pairing x.1 ((fun i => (a i).1 x) + fun i => (b i).1 x) = 0
    rw [pairing_add, ha x, hb x, add_zero]
  smul_mem' := by
    intro c a ha x
    change pairing x.1 (c • fun i => (a i).1 x) = 0
    rw [pairing_smul, ha x, mul_zero]

/-- Pointwise bivectors killed by the defining covector, with
holomorphic coefficient functions. Unlike a fiber count this constrains
a section simultaneously at every point. -/
def BivectorSections (d : ℤ) : Submodule ℂ (Fin 6 → sections d) where
  carrier := {a | ∀ (x : NZ) (j : Fin 4), iota x.1 (fun i => (a i).1 x) j = 0}
  zero_mem' := by intro x j; fin_cases j <;> simp [iota, skew, Fin.sum_univ_four]
  add_mem' := by
    intro a b ha hb x j
    change iota x.1 ((fun i => (a i).1 x) + fun i => (b i).1 x) j = 0
    rw [iota_linear_add, ha x j, hb x j, add_zero]
  smul_mem' := by
    intro c a ha x j
    change iota x.1 (c • fun i => (a i).1 x) j = 0
    rw [iota_linear_smul, ha x j, mul_zero]

/-- Extension through the tip is not imposed on the holomorphic data.
`DibaryonSections.equivalence` proves it as a consequence of
holomorphicity and homogeneity, including degree zero. -/
def realize (n : ℕ) : H n ≃ₗ[ℂ] sections n :=
  (DibaryonSections.equivalence n).trans
    (LinearEquiv.ofEq _ _ (D4GoldstinoLevels.nat_sections n).symm)

@[simp] theorem realize_apply (n : ℕ) (p : H n) (x : NZ) :
    (realize n p).1 x = eval x.1 p.1 := rfl

def realizeSlots (r n : ℕ) : (Fin r → H n) ≃ₗ[ℂ] (Fin r → sections n) :=
  LinearEquiv.piCongrRight fun _ => realize n

theorem slots_apply (r n : ℕ) (a : Fin r → H n) (i : Fin r) (x : NZ) :
    ((realizeSlots r n a i).1 x) = eval x.1 (a i).1 := rfl

theorem zero_iff_vanish (n : ℕ) (p : H n) :
    p = 0 ↔ ∀ x : NZ, eval x.1 p.1 = 0 := by
  constructor
  · rintro rfl x
    exact map_zero _
  · intro h
    apply (realize n).injective
    rw [map_zero]
    exact Subtype.ext (funext h)

theorem one_point (n : ℕ) (v : Fin 4 → H n) (x : NZ) :
    eval x.1 (one n v).1 =
      pairing x.1 (fun i => eval x.1 (v i).1) := by
  simp [one, pairing]

theorem skew_point (n : ℕ) (b : Fin 6 → H n) (i j : Fin 4) (x : NZ) :
    eval x.1 (skew b i j).1 =
      skew (fun k => eval x.1 (b k).1) i j := by
  fin_cases i <;> fin_cases j <;> simp [skew]

theorem two_point (n : ℕ) (b : Fin 6 → H n) (x : NZ) (j : Fin 4) :
    eval x.1 (two n b j).1 =
      iota x.1 (fun k => eval x.1 (b k).1) j := by
  change eval x.1 (one n (fun i => skew b i j)).1 = _
  simp only [one_point, pairing, iota, skew_point]

theorem tangent_iff (n : ℕ) (a : Fin 4 → H n) :
    realizeSlots 4 n a ∈ TangentSections n ↔ a ∈ LinearMap.ker (one n) := by
  change (∀ x : NZ, pairing x.1 (fun i => eval x.1 (a i).1) = 0) ↔ one n a = 0
  simpa only [← one_point] using (zero_iff_vanish _ _).symm

theorem bivector_iff (n : ℕ) (b : Fin 6 → H n) :
    realizeSlots 6 n b ∈ BivectorSections n ↔ b ∈ LinearMap.ker (two n) := by
  change (∀ (x : NZ) j, iota x.1 (fun i => eval x.1 (b i).1) j = 0) ↔ two n b = 0
  constructor
  · intro h; funext j
    exact (zero_iff_vanish _ _).2 fun x => (two_point n b x j).trans (h x j)
  · intro h x j
    rw [← two_point, h]; exact map_zero _

/-- Restricting the punctured-frame equivalence to the actual constrained
subspace. The converse/onto direction is indispensable here. -/
def restrictEquiv {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module ℂ V] [Module ℂ W] (e : V ≃ₗ[ℂ] W) (P : Submodule ℂ V)
    (Q : Submodule ℂ W) (h : ∀ x, e x ∈ Q ↔ x ∈ P) : P ≃ₗ[ℂ] Q where
  toFun x := ⟨e x, (h x).2 x.2⟩
  invFun y := ⟨e.symm y, (h _).1 (by simpa using y.2)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv y := Subtype.ext (e.apply_symm_apply _)
  map_add' x y := Subtype.ext (e.map_add _ _)
  map_smul' c x := Subtype.ext (e.map_smul c _)

def tangentEquiv (n : ℕ) : LinearMap.ker (one n) ≃ₗ[ℂ] TangentSections n :=
  restrictEquiv (realizeSlots 4 n) _ _ (tangent_iff n)

def bivectorEquiv (n : ℕ) : LinearMap.ker (two n) ≃ₗ[ℂ] BivectorSections n :=
  restrictEquiv (realizeSlots 6 n) _ _ (bivector_iff n)

local instance homFinite (n : ℕ) : Module.Finite ℂ (H n) :=
  Module.finite_of_finrank_pos (by
    rw [ABJM.four_variable_homogeneous_rank]
    exact Nat.choose_pos (by omega))

theorem tangent_rank (n : ℕ) :
    2 * Module.finrank ℂ (TangentSections n) = n * (n+2) * (n+3) := by
  rw [← (tangentEquiv n).finrank_eq]
  have h := (one n).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (D4GoldstinoKoszul.one_onto n), finrank_top] at h
  simp only [Module.finrank_pi_fintype, ABJM.four_variable_homogeneous_rank,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have a := D4BosonicCharacter.choose3 n
  have b := D4BosonicCharacter.choose3 (n+1)
  ring_nf at a b h ⊢
  omega

theorem bivector_rank (n : ℕ) :
    2 * Module.finrank ℂ (BivectorSections n) = n * (n+1) * (n+3) :=
  (bivectorEquiv n).finrank_eq ▸ D4GoldstinoKoszul.rank n

/-- Both external spin states of the actual one-Goldstino sector. -/
theorem first_shell (N : ℕ) :
    Module.finrank ℂ (Fin 2 → BivectorSections N) = N * (N+1) * (N+3) := by
  letI := Module.Finite.equiv (bivectorEquiv N)
  letI : AddCommGroup (BivectorSections N) := Module.addCommMonoidToAddCommGroup ℂ
  letI : Module.Free ℂ (BivectorSections N) := Module.Free.of_divisionRing ℂ _
  rw [Module.finrank_pi_fintype]
  simpa [two_mul] using bivector_rank N

theorem tangent_neg (k : ℕ) (hk : 0 < k) :
    Subsingleton (TangentSections (-(k:ℤ))) := by
  refine ⟨?_⟩
  intro a b
  apply Subtype.ext
  funext i
  have h := D4GoldstinoLevels.neg_sections k hk
  have z (v : sections (-(k:ℤ))) : (v.1 : NZ → ℂ) = 0 := by
    exact (eq_bot_iff.mp h) v.2
  exact Subtype.ext ((z _).trans (z _).symm)

theorem bivector_neg (k : ℕ) (hk : 0 < k) :
    Subsingleton (BivectorSections (-(k:ℤ))) := by
  refine ⟨?_⟩
  intro a b
  apply Subtype.ext
  funext i
  have h := D4GoldstinoLevels.neg_sections k hk
  have z (v : sections (-(k:ℤ))) : (v.1 : NZ → ℂ) = 0 := by
    exact (eq_bot_iff.mp h) v.2
  exact Subtype.ext ((z _).trans (z _).symm)

end AdS4CFT3.D4CollectiveAnalytic
#print axioms AdS4CFT3.D4CollectiveAnalytic.first_shell
#print axioms AdS4CFT3.D4CollectiveAnalytic.tangent_rank
