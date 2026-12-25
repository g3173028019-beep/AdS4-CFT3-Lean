import AdS4CFT3.TwistedRadialDeterminantSqueeze
import Mathlib.LinearAlgebra.Matrix.Block
/-!
# Determinant comparison without a minimum edge weight

A uniform eigenvalue estimate can overcount a single long gap N times.
For a determinant the natural invariant is instead the **product** of
edge weights. Changing coordinates to the differences along an ordered
path, together with one pinning measurement, has Jacobian equal to the
sum of the pinning coefficients. This gives the comparison core used to
retain individual gaps, rather than their maximum.
-/
noncomputable section
namespace AdS4CFT3.Twisted.RadialPinning
open Matrix Finset
open scoped Matrix

def cumulative (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => if (j ≤ i) then 1 else 0

theorem cumulative_det (N : ℕ) : (cumulative N).det=1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [cumulative]
  · intro i j h
    change i<j at h
    simp [cumulative,not_le.mpr h]

/-- Row zero measures the pinning column; the remaining rows measure
the oriented differences, independently of any edge weights. -/
def pathFrame {n : ℕ} (u : Fin (n+1)→ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  fun i j => Fin.cases (u j) (fun r =>
    (if j=r.succ then 1 else 0)-(if j=r.castSucc then 1 else 0)) i

theorem pathFrame_zero {n : ℕ} (u x : Fin (n+1)→ℝ) :
    (pathFrame u *ᵥ x) 0=∑ j,u j*x j := by rfl

theorem pathFrame_succ {n : ℕ} (u x : Fin (n+1)→ℝ) (r : Fin n) :
    (pathFrame u *ᵥ x) r.succ=x r.succ-x r.castSucc := by
  simp [pathFrame,Matrix.mulVec,dotProduct,sub_mul,ite_mul,sum_sub_distrib]

theorem frame_integral_succ {n : ℕ} (u : Fin (n+1)→ℝ) (r : Fin n) (j : Fin (n+1)) :
    (pathFrame u*cumulative (n+1)) r.succ j = if j=r.succ then 1 else 0 := by
  have f := pathFrame_succ u (fun i => cumulative (n+1) i j) r
  change (pathFrame u *ᵥ (fun i => cumulative (n+1) i j)) r.succ = _
  rw [f]
  simp only [cumulative]
  by_cases hj : j=r.succ
  · subst j
    have notle : ¬r.succ≤r.castSucc := by change ¬(r.val+1≤r.val); omega
    simp [notle]
  · have iff : j≤r.succ ↔ j≤r.castSucc := by
      change (j.val≤r.val+1) ↔ (j.val≤r.val)
      have neq : j.val≠r.val+1 := fun e => hj (Fin.ext e)
      omega
    simp [hj,iff]

theorem frame_integral_center {n : ℕ} (u : Fin (n+1)→ℝ) :
    (pathFrame u*cumulative (n+1)) 0 0 = ∑ j,u j := by
  simp [Matrix.mul_apply,pathFrame,cumulative]

theorem pathFrame_det {n : ℕ} (u : Fin (n+1)→ℝ) :
    (pathFrame u).det = ∑ j,u j := by
  let M := pathFrame u*cumulative (n+1)
  have up : M.IsUpperTriangular := by
    intro i j h
    change j < i at h
    cases i using Fin.cases with
    | zero => exact (Fin.not_lt_zero j h).elim
    | succ i =>
      change (pathFrame u*cumulative (n+1)) i.succ j=0
      rw [frame_integral_succ,if_neg (by omega)]
  have prod : M.det=∑ j,u j := by
    rw [Matrix.det_of_isUpperTriangular up,Fin.prod_univ_succ]
    simp [M,frame_integral_center,frame_integral_succ]
  simpa [M,det_mul,cumulative_det] using prod

theorem energy_pullback {N : ℕ} (S H : Matrix (Fin N) (Fin N) ℝ) (x : Fin N→ℝ) :
    energy (H.transpose*S*H) x = energy S (H *ᵥ x) := by
  rw [energy,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec]
  simp only [Matrix.vecMul_transpose,energy]

theorem det_unit_floor {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) (sym : S.IsHermitian)
    (floor : ∀ x,sqMass x≤energy S x) : 1≤S.det := by
  rw [sym.det_eq_prod_eigenvalues]
  apply one_le_prod₀
  intro i _
  let v := (sym.eigenvectorBasis i : Fin N→ℝ)
  have nz : v≠0 := (WithLp.ofLp_eq_zero 2).ne.2 (sym.eigenvectorBasis.orthonormal.ne_zero i)
  have bound := floor v
  have e : energy S v=sym.eigenvalues i*sqMass v := energy_eigenvector S sym i
  rw [e] at bound
  exact le_of_mul_le_mul_right (by simpa using bound : 1*sqMass v≤sym.eigenvalues i*sqMass v)
    (sqMass_pos nz)

/-- A Gram comparison. No Loewner monotonicity of individual matrix
entries or commutation assumption is used. -/
theorem det_gram_lower {N : ℕ} (S H : Matrix (Fin N) (Fin N) ℝ) (sym : S.IsHermitian)
    (hH : H.det≠0) (floor : ∀ x,sqMass (H *ᵥ x)≤energy S x) : H.det^2≤S.det := by
  let R := H⁻¹
  have canc (y : Fin N→ℝ) : H *ᵥ (R *ᵥ y)=y := by
    rw [Matrix.mulVec_mulVec,show H*R=1 from Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hH),
      Matrix.one_mulVec]
  have Ksym : (R.transpose*S*R).IsHermitian := by
    have hS : S.transpose=S := by simpa [Matrix.IsHermitian] using sym
    rw [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_mul,
      Matrix.transpose_mul,Matrix.transpose_transpose,hS,Matrix.mul_assoc]
  have g := det_unit_floor (R.transpose*S*R) Ksym fun y => by
    rw [energy_pullback]
    simpa only [canc y] using floor (R *ᵥ y)
  have eqn : H.det^2*(R.transpose*S*R).det=S.det := by
    simp only [R,det_mul,det_transpose,det_nonsing_inv,Ring.inverse_eq_inv]
    field_simp
  nlinarith only [mul_le_mul_of_nonneg_left g (sq_nonneg H.det),eqn]

#print axioms pathFrame_det
#print axioms det_gram_lower
end AdS4CFT3.Twisted.RadialPinning
