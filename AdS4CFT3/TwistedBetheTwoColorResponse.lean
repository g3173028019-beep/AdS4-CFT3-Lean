import AdS4CFT3.TwistedBetheRelativeCartan
/-!
# Exact U(2) × U(2) handle derivative and its angular-pole dependence

Eliminating the two central factors yields a two dimensional internal
Jacobian. Its determinant involves only the *sum* of diagonal and the
*sum* of crossed scattering coefficients. In the physical conjugate
chamber their real parts cancel separately, so one can compute the full
determinant using just three real dissipative weights. No assumption of
a symmetric cloud or equal self-scattering is made.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.RelativeCartan
open AdS4CFT3.Twisted.BetheCollectiveReduction
open Complex Matrix Finset
open scoped Matrix

/-- The four blocks of the operator on the quotient. -/
theorem relative_ll {n : ℕ} (k : ℂ) (g : Fin (n+1) → Fin (n+1) → ℂ) (i j : Fin n) :
    relativeJacobian k g (.inl i) (.inl j) =
      (if i=j then k - ∑ l,g i.succ l else 0) + (g i.succ 0 - g 0 0) := by
  simp [relativeJacobian, relativeBlock, differenceBlock, coordinates, nodeOrientation, jMatrix,
    Matrix.transpose_apply, Matrix.submatrix_apply, (Fin.succ_ne_zero j).symm]
  ring

theorem relative_lh {n : ℕ} (k : ℂ) (g : Fin (n+1) → Fin (n+1) → ℂ) (i j : Fin n) :
    relativeJacobian k g (.inl i) (.inr j) =
      g i.succ j.succ - g 0 j.succ - g i.succ 0 + g 0 0 := by
  simp [relativeJacobian, relativeBlock, differenceBlock, coordinates, nodeOrientation, jMatrix,
    Matrix.transpose_apply, Matrix.submatrix_apply, (Fin.succ_ne_zero j).symm]
  ring

theorem relative_hl {n : ℕ} (k : ℂ) (g : Fin (n+1) → Fin (n+1) → ℂ) (i j : Fin n) :
    relativeJacobian k g (.inr i) (.inl j) = -g j.succ i.succ - g 0 0 := by
  simp [relativeJacobian, relativeBlock, differenceBlock, coordinates, nodeOrientation, jMatrix,
    Matrix.transpose_apply, Matrix.submatrix_apply, (Fin.succ_ne_zero j).symm]

theorem relative_hh {n : ℕ} (k : ℂ) (g : Fin (n+1) → Fin (n+1) → ℂ) (i j : Fin n) :
    relativeJacobian k g (.inr i) (.inr j) =
      (if i=j then k + ∑ l,g l i.succ else 0) - g 0 j.succ + g 0 0 := by
  simp [relativeJacobian, relativeBlock, differenceBlock, coordinates, nodeOrientation, jMatrix,
    Matrix.transpose_apply, Matrix.submatrix_apply, (Fin.succ_ne_zero j).symm]

private def twoColors : Fin 2 ≃ Cartan 1 := (finSumFinEquiv (m:=1) (n:=1)).symm

private theorem two_det (M : Matrix (Cartan 1) (Cartan 1) ℂ) :
    M.det = M (.inl 0) (.inl 0) * M (.inr 0) (.inr 0) -
      M (.inl 0) (.inr 0) * M (.inr 0) (.inl 0) := by
  rw [←Matrix.det_submatrix_equiv_self twoColors M, Matrix.det_fin_two]
  rfl

theorem two_color_relative (k : ℂ) (g : Fin 2 → Fin 2 → ℂ) :
    (relativeJacobian (n:=1) k g).det =
      k^2 - (g 0 0 + g 1 1) * (g 0 1 + g 1 0) := by
  rw [two_det, relative_ll, relative_hh, relative_lh, relative_hl]
  have row (i : Fin 2) : (∑ l : Fin (1+1), g i l) = g i 0 + g i 1 := Fin.sum_univ_two _
  have col (i : Fin 2) : (∑ l : Fin (1+1), g l i) = g 0 i + g 1 i := Fin.sum_univ_two _
  norm_num [row,col]
  ring

theorem two_color_handle (k : ℂ) (g : Fin 2 → Fin 2 → ℂ) :
    (jMatrix k g).det = k^2 * (k^2 - (g 0 0 + g 1 1) * (g 0 1 + g 1 0)) := by
  exact (true_level_squared (n:=1) k g).trans (by rw [two_color_relative])

/-- In particular there is no dependence on the odd real part of an
off-diagonal conjugate scattering pair. -/
theorem paired_two_color {k : ℝ} (g : Fin 2 → Fin 2 → ℂ)
    (H : ∀ i j, star (g i j) = -g j i) :
    (jMatrix (k:ℂ) g).det =
      ((k^2 * (k^2 + ((-(g 0 0).im) + (-(g 1 1).im)) * (2 * (-(g 0 1).im))) : ℝ) : ℂ) := by
  have re (i j : Fin 2) : (g i j).re = -(g j i).re := by
    simpa using congrArg Complex.re (H i j)
  have im (i j : Fin 2) : (g i j).im = (g j i).im := by
    have e := congrArg Complex.im (H i j)
    simpa using e
  have d0 : (g 0 0).re = 0 := by linarith [re 0 0]
  have d1 : (g 1 1).re = 0 := by linarith [re 1 1]
  rw [two_color_handle]
  apply Complex.ext
  · simp [Complex.mul_re, Complex.mul_im, pow_two, d0, d1, ←im 0 1, re 1 0]
    <;> ring_nf <;> simp_all
  · simp [Complex.mul_re, Complex.mul_im, pow_two, d0, d1, ←im 0 1, re 1 0]
    <;> ring_nf <;> simp_all

theorem two_color_norm {k : ℝ} (g : Fin 2 → Fin 2 → ℂ)
    (H : ∀ i j, star (g i j) = -g j i)
    (P : ∀ i j, 0 < -(g i j).im) :
    ‖(jMatrix (k:ℂ) g).det‖ =
      k^2 * (k^2 + ((-(g 0 0).im) + (-(g 1 1).im)) * (2 * (-(g 0 1).im))) := by
  rw [paired_two_color g H, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _)
    (mul_nonneg (add_pos (P _ _) (P _ _)).le (mul_pos (by norm_num) (P _ _)).le))

theorem two_color_floor {k : ℝ} (hk : k ≠ 0) (g : Fin 2 → Fin 2 → ℂ)
    (H : ∀ i j, star (g i j) = -g j i)
    (P : ∀ i j, 0 < -(g i j).im) :
    k^4 < ‖(jMatrix (k:ℂ) g).det‖ := by
  rw [two_color_norm g H P]
  have pos := mul_pos (sq_pos_of_ne_zero hk)
    (mul_pos (add_pos (P 0 0) (P 1 1)) (mul_pos (by norm_num : (0:ℝ)<2) (P 0 1)))
  linarith [show k^2*(k^2+((-(g 0 0).im)+(-(g 1 1).im))*(2*(-(g 0 1).im))) =
    k^4+k^2*(((-(g 0 0).im)+(-(g 1 1).im))*(2*(-(g 0 1).im))) by ring]

#print axioms two_color_relative
#print axioms paired_two_color
#print axioms two_color_floor
end AdS4CFT3.Twisted.AlgebraicBethe.RelativeCartan
