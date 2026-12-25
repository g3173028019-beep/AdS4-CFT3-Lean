import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
/-!
# Exact two-mode elimination for a Bethe Jacobian

A simultaneous radial displacement is a right eigenmode and the difference
of the two node traces is a left eigenmode of the same level. They are
orthogonal, so they cannot be divided out by a usual one-dimensional
spectral projector. The triangular elimination below works also for a
Jordan block and at zero level. It requires neither positivity nor a simple
spectrum. The resulting minor is the induced map on the relative Cartan
space and retains the remaining modes, not an uncorrected principal minor.
-/
noncomputable section
namespace AdS4CFT3.Twisted.BetheCollectiveReduction
open Matrix Finset
open scoped Matrix
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

abbrev Pivot (ι : Type*) := Unit ⊕ ι

def anchored (v : ι → K) : Pivot ι → K := Sum.elim (fun _ => 1) v

def differenceBlock (M : Matrix (Pivot ι) (Pivot ι) K) (v : ι → K) :
    Matrix ι ι K := fun i j => M (.inr i) (.inr j) - v i * M (.inl ()) (.inr j)

private def shiftBasis (v : ι → K) : Matrix (Pivot ι) (Pivot ι) K :=
  Matrix.fromBlocks 1 0 (fun i _ => v i) 1

private def triangular (M : Matrix (Pivot ι) (Pivot ι) K) (v : ι → K) (k : K) :
    Matrix (Pivot ι) (Pivot ι) K := Matrix.fromBlocks
      (fun _ _ => k) (fun _ j => M (.inl ()) (.inr j)) 0 (differenceBlock M v)

private theorem shift_det (v : ι → K) : (shiftBasis v).det = 1 := by
  exact (Matrix.det_fromBlocks_zero₁₂ (1 : Matrix Unit Unit K)
    ((fun i _ => v i) : Matrix ι Unit K) (1 : Matrix ι ι K)).trans (by simp)

private theorem triangular_det (M : Matrix (Pivot ι) (Pivot ι) K) (v : ι → K) (k : K) :
    (triangular M v k).det = k * (differenceBlock M v).det := by
  exact (Matrix.det_fromBlocks_zero₂₁ ((fun _ _ => k) : Matrix Unit Unit K)
    ((fun _ j => M (.inl ()) (.inr j)) : Matrix Unit ι K) (differenceBlock M v)).trans
    (congrArg (fun x => x * (differenceBlock M v).det)
      (Matrix.det_unique ((fun _ _ => k) : Matrix Unit Unit K)))

private theorem shift_intertwines (M : Matrix (Pivot ι) (Pivot ι) K)
    (v : ι → K) (k : K) (h : M *ᵥ anchored v = k • anchored v) :
    M * shiftBasis v = shiftBasis v * triangular M v k := by
  have law (a : Pivot ι) :
      M a (.inl ()) + ∑ j, M a (.inr j) * v j = k * anchored v a := by
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, anchored] using congrFun h a
  ext a b
  cases a with
  | inl u =>
    cases u
    cases b with
    | inl w =>
      cases w
      simpa [shiftBasis, triangular, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.fromBlocks, Matrix.one_apply, anchored] using law (.inl ())
    | inr j =>
      simp [shiftBasis, triangular, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.fromBlocks, Matrix.one_apply]
  | inr i =>
    cases b with
    | inl w =>
      cases w
      simpa [shiftBasis, triangular, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.fromBlocks, Matrix.one_apply, anchored, mul_comm] using law (.inr i)
    | inr j =>
      simp [shiftBasis, triangular, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.fromBlocks, Matrix.one_apply, differenceBlock]

/-- Divide out a right eigenmode normalized to one at a pivot, with no
division by its eigenvalue. -/
theorem det_remove_right (M : Matrix (Pivot ι) (Pivot ι) K)
    (v : ι → K) (k : K) (h : M *ᵥ anchored v = k • anchored v) :
    M.det = k * (differenceBlock M v).det := by
  have e := congrArg Matrix.det (shift_intertwines M v k h)
  simpa [Matrix.det_mul, shift_det, triangular_det] using e

/-- The column version keeps a left eigenmode, not a second right one. -/
theorem det_remove_left (M : Matrix (Pivot ι) (Pivot ι) K)
    (v : ι → K) (k : K) (h : M.transpose *ᵥ anchored v = k • anchored v) :
    M.det = k * (differenceBlock M.transpose v).transpose.det := by
  simpa using det_remove_right M.transpose v k h

/-- A left eigenfunctional orthogonal to the removed right mode descends
unchanged on the unanchored components. -/
theorem left_descends (M : Matrix (Pivot ι) (Pivot ι) K) (v w : ι → K)
    (s k : K) (ortho : s + ∑ i, w i * v i = 0)
    (h : M.transpose *ᵥ (Sum.elim (fun _ : Unit => s) w) =
      k • (Sum.elim (fun _ : Unit => s) w)) :
    (differenceBlock M v).transpose *ᵥ w = k • w := by
  ext j
  have e := congrFun h (.inr j)
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.transpose_apply] at e
  change (∑ i, (M (.inr i) (.inr j) - v i * M (.inl ()) (.inr j)) * w i) = k * w j
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]
  have t : (∑ i, v i * M (.inl ()) (.inr j) * w i) =
      (∑ i, w i * v i) * M (.inl ()) (.inr j) := by
    rw [Finset.sum_mul]
    exact sum_congr rfl (fun i _ => by ring)
  rw [t, show (∑ i, w i * v i) = -s by linear_combination ortho]
  linear_combination e

/-- Relative block after the common shift and trace difference have both
been eliminated (size lower by two). -/
def relativeBlock (M : Matrix (Pivot (Pivot ι)) (Pivot (Pivot ι)) K)
    (v : Pivot ι → K) (w : ι → K) : Matrix ι ι K :=
  (differenceBlock (differenceBlock M v).transpose w).transpose

theorem det_remove_paired (M : Matrix (Pivot (Pivot ι)) (Pivot (Pivot ι)) K)
    (v : Pivot ι → K) (w : ι → K) (s k : K)
    (right : M *ᵥ anchored v = k • anchored v)
    (left : M.transpose *ᵥ Sum.elim (fun _ : Unit => s) (anchored w) =
      k • Sum.elim (fun _ : Unit => s) (anchored w))
    (cancel : s + ∑ i, anchored w i * v i = 0) :
    M.det = k^2 * (relativeBlock M v w).det := by
  have descended := left_descends M v (anchored w) s k cancel left
  rw [det_remove_right M v k right, det_remove_left _ w k descended]
  unfold relativeBlock
  ring

#print axioms det_remove_paired
end AdS4CFT3.Twisted.BetheCollectiveReduction
