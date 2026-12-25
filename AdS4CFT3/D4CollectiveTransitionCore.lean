import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

/-! # Occupation tensors of two triplets without identifying a triplet
with its dual

The internal kappa-fixed one-particle amplitudes transform by the
exterior square of a three-frame change. The two polarizations are
independent before taking higher exterior powers. We compute the
induced transition of every *extremal-weight* occupation and the scalar
and antisymmetric pieces in the mixed sectors. In particular the
fifth level is a defining vector twisted by the third determinant
power, not the level-one representation with a changed sign.

All cyclic products below are over a fixed oriented three-frame.
The polynomial identities hold even on singular matrices, although
only invertible matrices are used for changes of frame.
-/

noncomputable section
namespace AdS4CFT3.D4CollectiveTransitionCore
open Matrix
abbrev V := Fin 3 → ℂ
abbrev M := Matrix (Fin 3) (Fin 3) ℂ

/-- Columns are the images of (e₁∧e₂,e₂∧e₀,e₀∧e₁). -/
def cof (a : M) : M := fun i j =>
  a (i+1) (j+1) * a (i+2) (j+2) -
  a (i+1) (j+2) * a (i+2) (j+1)

theorem cof_adj (a : M) : cof a = a.adjugate.transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cof, Matrix.adjugate_fin_three] <;> ring

theorem cof_det (a : M) : (cof a).det = a.det^2 := by
  rw [cof_adj, Matrix.det_transpose, Matrix.det_adjugate]
  simp

theorem cof_twice (a : M) : cof (cof a) = a.det • a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cof, Matrix.det_fin_three, smul_eq_mul] <;> ring

theorem cof_comp (a b : M) : cof (a*b) = cof a * cof b := by
  simp [cof_adj, Matrix.adjugate_mul_distrib, Matrix.transpose_mul]

theorem cof_id : cof (1:M) = 1 := by simp [cof_adj]

theorem transpose_mul_cof (a : M) : a.transpose * cof a = a.det • (1 : M) := by
  rw [cof_adj, ← Matrix.transpose_mul, Matrix.adjugate_mul]
  simp

theorem cof_mul_transpose (a : M) : cof a * a.transpose = a.det • (1 : M) := by
  rw [cof_adj, ← Matrix.transpose_mul, Matrix.mul_adjugate]
  simp

def cross (u v : V) : V := fun i => u (i+1)*v (i+2) - u (i+2)*v (i+1)

theorem cross_action (a : M) (u v : V) :
    cross (a.mulVec u) (a.mulVec v) = (cof a).mulVec (cross u v) := by
  funext i; fin_cases i <;>
    simp [cross, cof, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

def volume (u v w : V) : ℂ := dotProduct u (cross v w)

theorem volume_action (a : M) (u v w : V) :
    volume (a.mulVec u) (a.mulVec v) (a.mulVec w) = a.det * volume u v w := by
  rw [volume, cross_action]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, volume, cross, cof,
    Matrix.det_fin_three] <;> ring

/-- `p=2`: this calculation distinguishes Λ²(Λ²W) from Λ²W and
from W*. The determinant twist is retained. -/
theorem two_in_one_spin (a : M) (u v : V) :
    cross ((cof a).mulVec u) ((cof a).mulVec v) =
      a.det • a.mulVec (cross u v) := by
  rw [cross_action, cof_twice, Matrix.smul_mulVec]

theorem three_in_one_spin (a : M) (u v w : V) :
    volume ((cof a).mulVec u) ((cof a).mulVec v) ((cof a).mulVec w) =
      a.det^2 * volume u v w := by
  rw [volume_action, cof_det]

theorem occupation_four (a : M) (u v w s : V) :
    volume ((cof a).mulVec u) ((cof a).mulVec v) ((cof a).mulVec w) •
        (cof a).mulVec s =
      a.det^2 • (cof a).mulVec (volume u v w • s) := by
  rw [three_in_one_spin, Matrix.mulVec_smul, smul_smul]

theorem occupation_five (a : M) (u v w s t : V) :
    volume ((cof a).mulVec u) ((cof a).mulVec v) ((cof a).mulVec w) •
        cross ((cof a).mulVec s) ((cof a).mulVec t) =
      a.det^3 • a.mulVec (volume u v w • cross s t) := by
  rw [three_in_one_spin, two_in_one_spin, Matrix.mulVec_smul, smul_smul, smul_smul]
  exact congrArg (fun z : ℂ => z • a.mulVec (cross s t)) (by ring)

theorem occupation_six (a : M) (u v w s t h : V) :
    volume ((cof a).mulVec u) ((cof a).mulVec v) ((cof a).mulVec w) *
        volume ((cof a).mulVec s) ((cof a).mulVec t) ((cof a).mulVec h) =
      a.det^4 * (volume u v w * volume s t h) := by
  rw [three_in_one_spin, three_in_one_spin]; ring

/-- Row index in the first spin column; column index in the second.
Each is a vector, so the second action uses transpose, not adjoint. -/
def tensorChange (a b t : M) : M := a * t * b.transpose

def pure (u v : V) : M := fun i j => u i * v j

theorem change_pure (a b : M) (u v : V) :
    tensorChange a b (pure u v) = pure (a.mulVec u) (b.mulVec v) := by
  ext i j
  simp [tensorChange, pure, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three] <;> ring

def symmetric (t : M) : M := (2:ℂ)⁻¹ • (t + t.transpose)
def alternating (t : M) : M := (2:ℂ)⁻¹ • (t - t.transpose)

theorem sym_split (t : M) : symmetric t + alternating t = t := by
  ext i j
  simp [symmetric, alternating, smul_eq_mul] <;> ring

theorem trans_split (t : M) :
    (symmetric t).transpose = symmetric t ∧
      (alternating t).transpose = - alternating t := by
  constructor <;> ext i j <;> simp [symmetric, alternating, smul_eq_mul] <;> ring

theorem symmetric_stable (a t : M) :
    symmetric (tensorChange a a t) = tensorChange a a (symmetric t) := by
  simp only [symmetric, tensorChange, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

theorem alternating_stable (a t : M) :
    alternating (tensorChange a a t) = tensorChange a a (alternating t) := by
  simp only [alternating, tensorChange, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- The antisymmetrization is deliberately not divided by two: its
value on a decomposable tensor is the standard cross product. -/
def antisymCoordinates (t : M) : V :=
  fun i => t (i+1) (i+2) - t (i+2) (i+1)

theorem antisym_pure (u v : V) :
    antisymCoordinates (pure u v) = cross u v := rfl

theorem antisym_action (a t : M) :
    antisymCoordinates (tensorChange a a t) = (cof a).mulVec (antisymCoordinates t) := by
  funext i; fin_cases i <;>
    simp [antisymCoordinates, tensorChange, Matrix.mul_apply, Matrix.mulVec, cof,
      dotProduct, Fin.sum_univ_three] <;> ring

/-- The mixed (1,1) antisymmetric channel has the same moving-vector
transition as (2,0) or (0,2). This is an actual equivariant projection. -/
theorem mixed_two (a t : M) :
    antisymCoordinates (tensorChange (cof a) (cof a) t) =
      a.det • a.mulVec (antisymCoordinates t) := by
  rw [antisym_action, cof_twice, Matrix.smul_mulVec]

theorem cof_scalar (s : ℂ) (a : M) : cof (s • a) = s^2 • cof a := by
  ext i j; simp [cof, smul_eq_mul]; ring

theorem mixed_four (a t : M) :
    antisymCoordinates (tensorChange (a.det • a) (a.det • a) t) =
      a.det^2 • (cof a).mulVec (antisymCoordinates t) := by
  rw [antisym_action, cof_scalar, Matrix.smul_mulVec]

/-- For an occupancy (1,2) spin distribution the canonical contraction
is a determinant weight, not a trivial scalar. -/
theorem mixed_three_trace (a t : M) :
    (tensorChange (cof a) (a.det • a) t).trace = a.det^2 * t.trace := by
  unfold tensorChange
  rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [Matrix.trace_mul_cycle, transpose_mul_cof]
  simp [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, pow_two, mul_assoc]

theorem mixed_three_identity (a : M) :
    tensorChange (cof a) (a.det • a) 1 = a.det^2 • (1 : M) := by
  simp [tensorChange, Matrix.transpose_smul, Matrix.mul_smul, cof_mul_transpose,
    smul_smul, pow_two]

def scalarPart (t : M) : M := (t.trace / 3) • (1:M)
def traceFreePart (t : M) : M := t - scalarPart t

theorem trace_scalar (t : M) : (scalarPart t).trace = t.trace := by
  simp [scalarPart, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one]

theorem trace_free (t : M) : (traceFreePart t).trace = 0 := by
  simp [traceFreePart, trace_scalar]

theorem scalar_stable (a t : M) :
    scalarPart (tensorChange (cof a) (a.det • a) t) =
      tensorChange (cof a) (a.det • a) (scalarPart t) := by
  rw [scalarPart, mixed_three_trace]
  unfold scalarPart
  have h (s : ℂ) : tensorChange (cof a) (a.det • a) (s • (1:M)) =
      s • tensorChange (cof a) (a.det • a) 1 := by
    simp [tensorChange, smul_smul, mul_comm]
  rw [h, mixed_three_identity, smul_smul]
  exact congrArg (fun z : ℂ => z • (1:M)) (by ring)

theorem tracefree_stable (a t : M) :
    traceFreePart (tensorChange (cof a) (a.det • a) t) =
      tensorChange (cof a) (a.det • a) (traceFreePart t) := by
  rw [traceFreePart, scalar_stable]
  simp [traceFreePart, tensorChange, Matrix.mul_sub, Matrix.sub_mul, smul_sub]

theorem mixed_direct (t : M) :
    scalarPart t + traceFreePart t = t ∧ (traceFreePart t).trace = 0 := by
  exact ⟨by unfold traceFreePart; abel, trace_free t⟩

end AdS4CFT3.D4CollectiveTransitionCore
#print axioms AdS4CFT3.D4CollectiveTransitionCore.occupation_five
#print axioms AdS4CFT3.D4CollectiveTransitionCore.mixed_three_trace
