import AdS4CFT3.CartesianHarmonics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Actual rotation curves on the real two-sphere
The angular Casimir on polynomials is identified with the negative sum
of second derivatives along ordinary coordinate-plane rotations, acting
on their actual restriction to the real unit sphere.
-/
namespace AdS4CFT3.SphereRotation
open MvPolynomial CartesianHarmonics
open scoped BigOperators
noncomputable section

/-- Ordinary rotation, convention x_i'=-x_j, x_j'=x_i. -/
def rotate (i j : Fin 3) (t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
    if i = j then x else fun k =>
      if k = i then Real.cos t*x i - Real.sin t*x j
      else if k = j then Real.sin t*x i+Real.cos t*x j
      else x k

def velocity (i j : Fin 3) (x : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
    if i = j then 0 else if k = i then -x j else if k = j then x i else 0

theorem rotate_zero (i j : Fin 3) (x : Fin 3 → ℝ) : rotate i j 0 x = x := by
  funext k
  unfold rotate
  by_cases hij : i = j
  · simp [hij]
  · by_cases hki : k = i
    · simp [hij,hki]
    · by_cases hkj : k = j
      · simp [hij,Ne.symm hij,hki,hkj]
      · simp [hij,Ne.symm hij,hki,hkj]

theorem rotate_norm (i j : Fin 3) (t : ℝ) (x : Fin 3 → ℝ) :
    ∑ k, (rotate i j t x k)^2 = ∑ k, (x k)^2 := by
  fin_cases i <;> fin_cases j <;>
    simp [rotate,Fin.sum_univ_three] <;>
    nlinarith [Real.sin_sq_add_cos_sq t]

def rotateSphere (i j : Fin 3) (t : ℝ) (x : TwoSphere) : TwoSphere :=
  ⟨rotate i j t x.val, (rotate_norm i j t x.val).trans x.property⟩

theorem rotate_velocity (i j : Fin 3) (x : Fin 3 → ℝ) (k : Fin 3) (t : ℝ) :
    HasDerivAt (fun u => rotate i j u x k) (velocity i j (rotate i j t x) k) t := by
  by_cases hij : i = j
  · simp [rotate,velocity,hij]
    exact hasDerivAt_const t _
  · by_cases hki : k = i
    · subst k
      simp [rotate,velocity,hij,Ne.symm hij]
      have h := ((Real.hasDerivAt_cos t).mul_const (x i)).sub
        ((Real.hasDerivAt_sin t).mul_const (x j))
      convert h using 1 <;> ring
    · by_cases hkj : k = j
      · subst k
        simp [rotate,velocity,hij,Ne.symm hij]
        have h := ((Real.hasDerivAt_sin t).mul_const (x i)).add
          ((Real.hasDerivAt_cos t).mul_const (x j))
        convert h using 1 <;> ring
      · simp [rotate,velocity,hij,hki,hkj]
        exact hasDerivAt_const t _

/-- Polynomial evaluation along a differentiable coordinate curve. -/
theorem eval_curve_deriv (p : CPoly) (g : Fin 3 → ℝ → ℂ) (v : Fin 3 → ℂ)
    (t : ℝ) (hg : ∀ j, HasDerivAt (g j) (v j) t) :
    HasDerivAt (fun u : ℝ => eval (fun j => g j u) p)
      (∑ j : Fin 3, v j * eval (fun k => g k t) (pderiv j p)) t := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [pderiv_C, map_zero, mul_zero, Finset.sum_const_zero, eval_C]
    exact hasDerivAt_const _ _
  | add p q hp hq =>
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p i hp =>
    have h := hp.mul (hg i)
    simp only [map_mul, eval_X, pderiv_mul, map_add, map_mul, eval_X, mul_add,
      Finset.sum_add_distrib] at *
    convert h using 1
    simp [pderiv_X,Pi.single_apply,Finset.sum_ite_eq, ← Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]


theorem rotation_generator_sum (p : CPoly) (i j : Fin 3) (x : Fin 3 → ℝ) :
    (∑ k : Fin 3, (velocity i j x k : ℂ) *
      eval (fun k => (x k:ℂ)) (pderiv k p)) =
      eval (fun k => (x k:ℂ)) (AngularCasimir.planeRotation i j p) := by
  fin_cases i <;> fin_cases j <;>
    simp [velocity,AngularCasimir.planeRotation,Fin.sum_univ_three] <;> ring

theorem rotation_eval_hasDerivAt (p : CPoly) (i j : Fin 3) (x : TwoSphere) (t : ℝ) :
    HasDerivAt (fun u => restrictSphere p (rotateSphere i j u x))
      (restrictSphere (AngularCasimir.planeRotation i j p) (rotateSphere i j t x)) t := by
  have h := eval_curve_deriv p (fun k u => (rotate i j u x.val k : ℂ))
    (fun k => (velocity i j (rotate i j t x.val) k : ℂ)) t
    (fun k => (rotate_velocity i j x.val k t).ofReal_comp)
  rw [rotation_generator_sum] at h
  exact h

theorem rotation_eval_second (p : CPoly) (i j : Fin 3) (x : TwoSphere) (t : ℝ) :
    deriv (deriv (fun u => restrictSphere p (rotateSphere i j u x))) t =
      restrictSphere (AngularCasimir.planeRotation i j (AngularCasimir.planeRotation i j p))
        (rotateSphere i j t x) := by
  have h : deriv (fun u => restrictSphere p (rotateSphere i j u x)) =
      fun u => restrictSphere (AngularCasimir.planeRotation i j p) (rotateSphere i j u x) := by
    funext u
    exact (rotation_eval_hasDerivAt p i j x u).deriv
  rw [h]
  exact (rotation_eval_hasDerivAt (AngularCasimir.planeRotation i j p) i j x t).deriv

def angularOperator (f : TwoSphere → ℂ) (x : TwoSphere) : ℂ :=
  -(1/2:ℂ) * ∑ i : Fin 3, ∑ j : Fin 3,
    deriv (deriv (fun u => f (rotateSphere i j u x))) 0

theorem sphere_rotation_casimir (p : CPoly) (x : TwoSphere) :
    angularOperator (restrictSphere p) x = restrictSphere (AngularCasimir.sphereCasimir p) x := by
  unfold angularOperator AngularCasimir.sphereCasimir
  simp_rw [rotation_eval_second]
  have hz (i j : Fin 3) : rotateSphere i j 0 x = x := by
    apply Subtype.ext; exact rotate_zero i j x.val
  simp_rw [hz]
  simp [restrictSphere,map_sum]

/-- Actual nonzero functions on S², with the angular Laplacian realized
by second derivatives along rotation curves, are eigenfunctions. -/
theorem sphere_eigenfunction (l : ℕ) (m : ℤ) (hm : m.natAbs ≤ l) :
    let f := restrictSphere (cartesianHarmonic m l)
    f ≠ 0 ∧ ∀ x : TwoSphere, angularOperator f x = (l:ℂ)*(l+1)*f x := by
  dsimp only
  refine ⟨cartesian_restriction_nonzero m l hm,?_⟩
  intro x
  rw [sphere_rotation_casimir, (cartesian_harmonic_eigenvalue m l hm).2.2]
  simp [restrictSphere, map_mul, map_add]

end
end AdS4CFT3.SphereRotation
#print axioms AdS4CFT3.SphereRotation.eval_curve_deriv

#print axioms AdS4CFT3.SphereRotation.sphere_eigenfunction
