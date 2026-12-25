import AdS4CFT3.TwistedBetheWallCofactor
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
/-!
# The simultaneous-wall polynomial of the actual logarithmic Bethe Jacobian

Keep the excised, off-diagonal scattering fixed and scale the diagonal
self-scattering weights by a common formal parameter. The coefficients
come from principal response minors. In rank N > 0 the nominal degree
N always cancels. The first surviving homogeneous coefficient is an
explicit common return cofactor times the sum of complementary products.
This identity handles inhomogeneous weights and does not exchange a wall
limit with a large-rank limit.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.WallTransfer
open Matrix Finset Polynomial
open scoped Matrix Polynomial

variable {N : ℕ}
def polePolynomial (T : Matrix (Fin N) (Fin N) ℂ) (d : Fin N → ℂ) : ℂ[X] :=
  (1 + (X : ℂ[X]) • (diagonal d * T).map C).det

theorem eval_polePolynomial (T : Matrix (Fin N) (Fin N) ℂ) (d : Fin N → ℂ) (t : ℂ) :
    (polePolynomial T d).eval t = (1 + t • (diagonal d * T)).det := by
  rw [polePolynomial, ← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i=j <;> simp [Matrix.one_apply,h]

/-- The asymptotic parameter multiplies only the chosen self-weights.
No singular inverse of the unexcised Jacobian is used. -/
theorem exact_wall_path {k : ℝ} (hk : k≠0) (g : Fin N → Fin N → ℂ)
    (Y : ∀ i j,i≠j → 0 < -(g i j).im) (d : Fin N→ℂ) (t : ℂ) :
    let J := jMatrix (k:ℂ) (removeSelf g)
    (jMatrix (k:ℂ) (withSelf (removeSelf g) (t • d))).det =
      J.det * (polePolynomial (wallTransfer J) d).eval t := by
  dsimp only
  rw [det_self_update _ _ _ (excised_regular hk Y), eval_polePolynomial,
    Matrix.diagonal_smul, Matrix.smul_mul]

def sectorMinor (T : Matrix (Fin N) (Fin N) ℂ) (s : Finset (Fin N)) : ℂ :=
  (T.submatrix (Subtype.val : s → Fin N) (Subtype.val : s → Fin N)).det

theorem scaled_minor (T : Matrix (Fin N) (Fin N) ℂ) (d : Fin N → ℂ)
    (s : Finset (Fin N)) :
    sectorMinor (diagonal d * T) s = (∏ i ∈ s,d i) * sectorMinor T s := by
  let U := T.submatrix (Subtype.val : s → Fin N) (Subtype.val : s → Fin N)
  have fac : (diagonal d * T).submatrix (Subtype.val : s → Fin N) Subtype.val =
      diagonal (fun i : s => d i) * U := by
    ext i j
    simp [U]
  rw [sectorMinor, fac, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_coe_sort]
  rfl

theorem pole_coeff (T : Matrix (Fin N) (Fin N) ℂ) (d : Fin N → ℂ) (m : ℕ) :
    (polePolynomial T d).coeff m =
      ∑ s ∈ (univ : Finset (Fin N)).powersetCard m, (∏ i ∈ s,d i)*sectorMinor T s := by
  rw [polePolynomial,Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
  exact Finset.sum_congr rfl fun s _ => scaled_minor T d s

theorem minor_univ (T : Matrix (Fin N) (Fin N) ℂ) : sectorMinor T univ = T.det := by
  let e : (↑(univ : Finset (Fin N))) ≃ Fin N :=
    { toFun := Subtype.val, invFun := fun i => ⟨i,mem_univ _⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  exact Matrix.det_submatrix_equiv_self e T

theorem pole_full (T : Matrix (Fin N) (Fin N) ℂ) (d : Fin N → ℂ) :
    (polePolynomial T d).coeff N = (∏ i,d i)*T.det := by
  have h : (univ : Finset (Fin N)).powersetCard N = {univ} := by
    simpa using powersetCard_self (univ : Finset (Fin N))
  rw [pole_coeff,h]
  simp [minor_univ]

theorem pole_degree_drop {n : ℕ} (T : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (d : Fin (n+1) → ℂ) (null : T.det=0) : (polePolynomial T d).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro m hm
  rcases Nat.eq_or_lt_of_le (Nat.succ_le.mpr hm) with h|h
  · subst m; rw [pole_full,null,mul_zero]
  · rw [pole_coeff, powersetCard_eq_empty.mpr (by simpa using h), sum_empty]

theorem penultimate_sets (n : ℕ) :
    (univ : Finset (Fin (n+1))).powersetCard n =
      univ.image (fun i : Fin (n+1) => univ.erase i) := by
  ext s
  constructor
  · intro h
    have hc : sᶜ.card=1 := by simp [card_compl,(mem_powersetCard.mp h).2]
    obtain ⟨a,ha⟩ := card_eq_one.mp hc
    refine mem_image.mpr ⟨a,mem_univ _,?_⟩
    ext j
    have hmem : j ∈ sᶜ ↔ j=a := by rw [ha,mem_singleton]
    simpa using (not_congr hmem).symm
  · intro h
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact mem_powersetCard.mpr ⟨subset_univ _, by simp⟩

theorem erased_sector {n : ℕ} (T : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (j : Fin (n+1)) : sectorMinor T (univ.erase j) = principalCap T j := by
  let e : (↑((univ : Finset (Fin (n+1))).erase j)) ≃ {i : Fin (n+1) // i≠j} :=
    { toFun := fun i => ⟨i,(mem_erase.mp i.property).1⟩
      invFun := fun i => ⟨i,mem_erase.mpr ⟨i.property,mem_univ _⟩⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [cap_of_grounded]
  exact Matrix.det_submatrix_equiv_self e (grounded T j)

/-- No cancellation between different minors is hidden here: all rank
N-1 cofactors have the same complex value, even though T need not be
normal. -/
theorem pole_penultimate {n : ℕ} (T : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (d : Fin (n+1)→ℂ) (cof : ∀ p,principalCap T p = principalCap T 0) :
    (polePolynomial T d).coeff n =
      (∑ i, ∏ j ∈ univ.erase i,d j)*principalCap T 0 := by
  rw [pole_coeff,penultimate_sets,Finset.sum_image (erase_injOn _),Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [erased_sector,cof i]

theorem physical_wall_coefficients {n : ℕ} {k : ℝ} (hk : k≠0)
    (g : Fin (n+1) → Fin (n+1) → ℂ) (Y : ∀ i j,i≠j → 0 < -(g i j).im)
    (d : Fin (n+1)→ℂ) :
    let T := wallTransfer (jMatrix (k:ℂ) (removeSelf g))
    (polePolynomial T d).natDegree ≤ n ∧ principalCap T 0 ≠ 0 ∧
      (polePolynomial T d).coeff n =
        (∑ i, ∏ j ∈ univ.erase i,d j)*principalCap T 0 := by
  dsimp only
  have C := physical_cap hk g Y
  have hkc : (k:ℂ)≠0 := by exact_mod_cast hk
  exact ⟨pole_degree_drop _ d (transfer_singular (by omega) hkc _ (excised_regular hk Y)),
    C.1,pole_penultimate _ d C.2⟩

#print axioms physical_wall_coefficients
#print axioms exact_wall_path
end AdS4CFT3.Twisted.AlgebraicBethe.WallTransfer
