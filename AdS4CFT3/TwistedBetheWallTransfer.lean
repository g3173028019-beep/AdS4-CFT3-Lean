import AdS4CFT3.TwistedBetheRelativeCartan
import Mathlib.LinearAlgebra.Matrix.SchurComplement
/-!
# Remove the true self-scattering poles before taking any determinant bound

Write the original logarithmic Jacobian as J₀ + U D V where J₀ omits
all diagonal self-scattering and D contains their actual, possibly
unbounded, weights. U inserts the same source in the two nodes, and V
reads the signed difference on each pair of nodes. The exact wall
transfer T = V J₀⁻¹ U has a common-shift null vector. Consequently the
naive product of all N wall poles **cannot** be the highest nonvanishing
homogeneous term. No size or spacing assumption appears.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.WallTransfer
open AdS4CFT3.Twisted.BetheCollectiveReduction
open RelativeCartan Matrix Finset
open scoped Matrix

def removeSelf {N : ℕ} (g : Fin N → Fin N → ℂ) (i j : Fin N) : ℂ :=
  if i=j then 0 else g i j

def withSelf {N : ℕ} (g : Fin N → Fin N → ℂ) (d : Fin N → ℂ) (i j : Fin N) : ℂ :=
  g i j + if i=j then d i else 0

theorem recover_weights {N : ℕ} (g : Fin N → Fin N → ℂ) :
    withSelf (removeSelf g) (fun i => g i i) = g := by
  funext i j
  by_cases h : i=j
  · subst j; simp [withSelf, removeSelf]
  · simp [withSelf, removeSelf, h]

def pairedInput (N : ℕ) : Matrix (Cartan N) (Fin N) ℂ :=
  fun u j => match u with
  | .inl i | .inr i => if i=j then 1 else 0

def pairedRead (N : ℕ) : Matrix (Fin N) (Cartan N) ℂ :=
  fun i u => match u with
  | .inl j => if i=j then -1 else 0
  | .inr j => if i=j then 1 else 0

theorem input_one (N : ℕ) : pairedInput N *ᵥ (1 : Fin N → ℂ) = 1 := by
  ext u
  cases u <;> simp [Matrix.mulVec, dotProduct, pairedInput]

theorem read_one (N : ℕ) : pairedRead N *ᵥ (1 : Point N) = 0 := by
  ext i
  simp [Matrix.mulVec, dotProduct, pairedRead, Fintype.sum_sum_type]

theorem read_input_zero (N : ℕ) : pairedRead N * pairedInput N = 0 := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, pairedInput, pairedRead,
    ite_mul, mul_ite]
  split_ifs <;> norm_num

theorem self_update {N : ℕ} (k : ℂ) (g : Fin N → Fin N → ℂ) (d : Fin N → ℂ) :
    jMatrix k (withSelf g d) = jMatrix k g + pairedInput N * Matrix.diagonal d * pairedRead N := by
  ext u v
  rcases u with (i | i) <;> rcases v with (j | j)
  all_goals
    simp [jMatrix, withSelf, pairedInput, pairedRead, Matrix.add_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, Finset.sum_add_distrib, ite_mul, mul_ite]
    <;> split_ifs <;> simp_all <;> ring

def wallTransfer {N : ℕ} (J : Matrix (Cartan N) (Cartan N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ := pairedRead N * J⁻¹ * pairedInput N

/-- Matrix determinant lemma on the exact two-node Cartan Jacobian. -/
theorem det_self_update {N : ℕ} (k : ℂ) (g : Fin N → Fin N → ℂ) (d : Fin N → ℂ)
    (h : (jMatrix k g).det ≠ 0) :
    (jMatrix k (withSelf g d)).det = (jMatrix k g).det *
      (1 + Matrix.diagonal d * wallTransfer (jMatrix k g)).det := by
  rw [self_update, Matrix.mul_assoc, Matrix.det_add_mul _ _ (isUnit_iff_ne_zero.mpr h)]
  simp only [wallTransfer, Matrix.mul_assoc]

theorem inverse_common_shift {N : ℕ} {k : ℂ} (hk : k ≠ 0)
    (g : Fin N → Fin N → ℂ) (h : (jMatrix k g).det ≠ 0) :
    (jMatrix k g)⁻¹ *ᵥ (1 : Point N) = k⁻¹ • (1 : Point N) := by
  apply Matrix.mulVec_injective_of_det_ne_zero h
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
    Matrix.one_mulVec, Matrix.mulVec_smul, common_shift, smul_smul, inv_mul_cancel₀ hk, one_smul]

/-- Uniform self-scattering cannot propagate through the difference
readout. The finite Bethe Jacobian is signed, so this is not a positivity
claim about T. -/
theorem transfer_null {N : ℕ} {k : ℂ} (hk : k ≠ 0)
    (g : Fin N → Fin N → ℂ) (h : (jMatrix k g).det ≠ 0) :
    wallTransfer (jMatrix k g) *ᵥ 1 = 0 := by
  rw [wallTransfer, ←Matrix.mulVec_mulVec, input_one, ←Matrix.mulVec_mulVec,
    inverse_common_shift hk g h, Matrix.mulVec_smul, read_one, smul_zero]

theorem transfer_singular {N : ℕ} (hn : 0<N) {k : ℂ} (hk : k ≠ 0)
    (g : Fin N → Fin N → ℂ) (h : (jMatrix k g).det ≠ 0) :
    (wallTransfer (jMatrix k g)).det = 0 := by
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨1, ?_, transfer_null hk g h⟩
  intro bad
  have e := congrFun bad (⟨0,hn⟩ : Fin N)
  exact one_ne_zero (by simpa using e : (1:ℂ)=0)

/-- No inverse of D is used in this version. In particular exact vanishing
self-couplings are allowed. -/
theorem actual_wall_transfer {N : ℕ} (k : ℂ) (g : Fin N → Fin N → ℂ)
    (h : (jMatrix k (removeSelf g)).det ≠ 0) :
    (jMatrix k g).det = (jMatrix k (removeSelf g)).det *
      (1 + Matrix.diagonal (fun i => g i i) * wallTransfer (jMatrix k (removeSelf g))).det := by
  have e := det_self_update k (removeSelf g) (fun i => g i i) h
  rwa [recover_weights] at e

/-- This determinant times the product of the individual self weights
is the exact ratio, even for independently varying exponentially large
weights. This is an exact finite-rank identity, not a large-N estimate. -/
theorem inverse_weight_split {N : ℕ} (k : ℂ) (g : Fin N → Fin N → ℂ)
    (d : Fin N → ℂ) (hd : ∀ i,d i ≠ 0) (h : (jMatrix k g).det ≠ 0) :
    (jMatrix k (withSelf g d)).det =
      (jMatrix k g).det * (∏ i,d i) *
        (Matrix.diagonal (fun i => (d i)⁻¹) + wallTransfer (jMatrix k g)).det := by
  have invD : Matrix.diagonal d * Matrix.diagonal (fun i => (d i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases e : i=j
    · subst j; simp [hd i]
    · simp [Matrix.diagonal_apply, Matrix.one_apply, e]
  have fact : Matrix.diagonal d * (Matrix.diagonal (fun i => (d i)⁻¹) + wallTransfer (jMatrix k g)) =
      1 + Matrix.diagonal d * wallTransfer (jMatrix k g) := by rw [Matrix.mul_add, invD]
  rw [det_self_update k g d h, ←fact, Matrix.det_mul, Matrix.det_diagonal, mul_assoc]

#print axioms actual_wall_transfer
#print axioms transfer_singular
#print axioms inverse_weight_split
end AdS4CFT3.Twisted.AlgebraicBethe.WallTransfer
