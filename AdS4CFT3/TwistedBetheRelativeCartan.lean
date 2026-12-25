import AdS4CFT3.TwistedBetheJacobian
import AdS4CFT3.TwistedBetheCollectiveReduction
/-!
# The exact relative Cartan determinant at any positive rank

For the actual two-node logarithmic Bethe Jacobian the common-shift mode
is a right eigenvector of level k while the signed trace is a left
eigenvector of level k. They pair to zero. We extract both exact factors
without assuming the existence of two independent **right** eigenvectors.
For rank n+1 the resulting explicit relative operator has size 2n. All
remaining dependence on the scattering geometry is retained in this
operator. In particular at rank one the full determinant is exactly k²,
even for arbitrarily singular (finite) scattering coefficients.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.RelativeCartan
open AdS4CFT3.Twisted.BetheCollectiveReduction
open Matrix Finset
open scoped Matrix

/-- Trace of the second gauge node minus trace of the first. -/
def nodeOrientation (N : ℕ) : Cartan N → ℂ :=
  Sum.elim (fun _ => -1) (fun _ => 1)

/-- All pair interactions depend on differences only. -/
theorem common_shift {N : ℕ} (k : ℂ) (g : Fin N → Fin N → ℂ) :
    jMatrix k g *ᵥ (1 : Point N) = k • (1 : Point N) := by
  ext u
  rw [jac_action]
  cases u <;> simp [tangent]

/-- The signs in the two row blocks cancel in the signed left trace,
also when the kernel has no permutation or conjugation symmetry. -/
theorem trace_difference {N : ℕ} (k : ℂ) (g : Fin N → Fin N → ℂ) :
    (jMatrix k g).transpose *ᵥ nodeOrientation N = k • nodeOrientation N := by
  ext u
  cases u with
  | inl i =>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, jMatrix,
      Matrix.transpose_apply, nodeOrientation, Finset.sum_neg_distrib] <;> ring
  | inr j =>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, jMatrix,
      Matrix.transpose_apply, nodeOrientation, Finset.sum_neg_distrib] <;> ring

theorem null_pairing (N : ℕ) : nodeOrientation N ⬝ᵥ (1 : Point N) = 0 := by
  simp [nodeOrientation, dotProduct, Fintype.sum_sum_type]

/-- Two pivots followed by the relative Cartan: low 0, high 0, then
low 1 through low n and high 1 through high n. -/
def coordinates (n : ℕ) : Pivot (Pivot (Cartan n)) ≃ Cartan (n+1) where
  toFun := Sum.elim (fun _ => .inl 0)
    (Sum.elim (fun _ => .inr 0) (Sum.map Fin.succ Fin.succ))
  invFun := Sum.elim
    (Fin.cases (.inl ()) (fun i => .inr (.inr (.inl i))))
    (Fin.cases (.inr (.inl ())) (fun j => .inr (.inr (.inr j))))
  left_inv := by
    rintro (⟨⟩ | (⟨⟩ | (i | j))) <;> rfl
  right_inv := by
    rintro (i | j)
    · cases i using Fin.cases <;> rfl
    · cases j using Fin.cases <;> rfl

private theorem pull_eigen {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix n n ℂ) (e : m ≃ n) (v : n → ℂ) (k : ℂ) (h : M *ᵥ v = k • v) :
    M.submatrix e e *ᵥ (v ∘ e) = k • (v ∘ e) := by
  rw [Matrix.submatrix_mulVec_equiv]
  have he : (v ∘ e) ∘ e.symm = v := by ext; simp
  rw [he, h]
  rfl

def relativeJacobian {n : ℕ} (k : ℂ) (g : Fin (n+1) → Fin (n+1) → ℂ) :
    Matrix (Cartan n) (Cartan n) ℂ :=
  relativeBlock ((jMatrix k g).submatrix (coordinates n) (coordinates n))
    (1 : Pivot (Cartan n) → ℂ) (nodeOrientation n)

theorem true_level_squared {n : ℕ} (k : ℂ) (g : Fin (n+1) → Fin (n+1) → ℂ) :
    (jMatrix k g).det = k^2 * (relativeJacobian k g).det := by
  let E := coordinates n
  let M := (jMatrix k g).submatrix E E
  let v : Pivot (Cartan n) → ℂ := 1
  let w := nodeOrientation n
  have r : (1 : Point (n+1)) ∘ E = anchored v := by
    funext i
    rcases i with (⟨⟩ | x) <;> rfl
  have l : nodeOrientation (n+1) ∘ E =
      Sum.elim (fun _ : Unit => (-1:ℂ)) (anchored w) := by
    funext i
    rcases i with (⟨⟩ | (⟨⟩ | (i | j))) <;> rfl
  have hr := pull_eigen (jMatrix k g) E 1 k (common_shift k g)
  rw [r] at hr
  have hl := pull_eigen (jMatrix k g).transpose E (nodeOrientation (n+1)) k (trace_difference k g)
  rw [l] at hl
  have cancel : (-1:ℂ) + ∑ i, anchored w i * v i = 0 := by
    simp [w, v, anchored, nodeOrientation, Fintype.sum_sum_type]
  have H := det_remove_paired M v w (-1) k hr hl cancel
  simpa [M, E, relativeJacobian, Matrix.det_submatrix_equiv_self, w, v] using H

theorem rank_one_level_squared (k : ℂ) (g : Fin 1 → Fin 1 → ℂ) :
    (jMatrix k g).det = k^2 := by
  simpa using true_level_squared (n:=0) k g

theorem relative_regular_iff {n : ℕ} {k : ℂ} (hk : k ≠ 0)
    (g : Fin (n+1) → Fin (n+1) → ℂ) :
    (relativeJacobian k g).det ≠ 0 ↔ (jMatrix k g).det ≠ 0 := by
  rw [true_level_squared]
  simp [hk]

/-- A fixed nonzero physical level contributes precisely this constant
shift to the finite-rank log determinant, independent of fugacities and
rank. Nonzero on both sides is needed because Lean's log vanishes at 0. -/
theorem log_norm_split {n : ℕ} {k : ℂ} (hk : k ≠ 0)
    (g : Fin (n+1) → Fin (n+1) → ℂ) (h : (jMatrix k g).det ≠ 0) :
    Real.log ‖(jMatrix k g).det‖ =
      2 * Real.log ‖k‖ + Real.log ‖(relativeJacobian k g).det‖ := by
  have hr := (relative_regular_iff hk g).2 h
  rw [true_level_squared, norm_mul, norm_pow,
    Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr hk)) (norm_ne_zero_iff.mpr hr),
    Real.log_pow]
  norm_num

#print axioms true_level_squared
#print axioms log_norm_split
end AdS4CFT3.Twisted.AlgebraicBethe.RelativeCartan
