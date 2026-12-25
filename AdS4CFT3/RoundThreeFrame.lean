import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Tactic
/-! # Actual orthonormal frame and connection of the unit quaternion S³
E_i(q)=q i,q j,q k are tangent to the unit sphere. The Levi–Civita
coefficients below are obtained by projecting their ambient Fréchet
derivatives; the Lie bracket is Mathlib's actual vector-field bracket.
-/
noncomputable section
namespace AdS4CFT3.OneLoop.Frame
open Quaternion
open scoped Quaternion RealInnerProductSpace
abbrev H := ℍ[ℝ]
def axis : Fin 3 → H := ![⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,0,1⟩]
def frame (i : Fin 3) (q : H) := q*axis i
def eps (i j k : Fin 3) : ℝ :=
  if (i=0 ∧ j=1 ∧ k=2) ∨ (i=1 ∧ j=2 ∧ k=0) ∨ (i=2 ∧ j=0 ∧ k=1) then 1
  else if (j=0 ∧ i=1 ∧ k=2) ∨ (j=1 ∧ i=2 ∧ k=0) ∨ (j=2 ∧ i=0 ∧ k=1) then -1 else 0
private theorem dot (q p : H) : inner ℝ q p =
    q.re*p.re+q.imI*p.imI+q.imJ*p.imJ+q.imK*p.imK := by
  rw [Quaternion.inner_def,Quaternion.re_mul];simp
theorem frame_tangent (q : H) (i : Fin 3) : inner ℝ q (frame i q)=0 := by
  fin_cases i <;> simp [dot,frame,axis,Quaternion.re_mul,Quaternion.imI_mul,
    Quaternion.imJ_mul,Quaternion.imK_mul] <;> ring
theorem frame_orthogonal (q : H) (i j : Fin 3) :
    inner ℝ (frame i q) (frame j q) = if i=j then Quaternion.normSq q else 0 := by
  rw [dot]
  fin_cases i <;> fin_cases j <;> simp [frame,axis,Quaternion.re_mul,Quaternion.imI_mul,
    Quaternion.imJ_mul,Quaternion.imK_mul,Quaternion.normSq_def'] <;> ring
theorem frame_orthonormal {q : H} (hq : ‖q‖=1) (i j : Fin 3) :
    inner ℝ (frame i q) (frame j q) = if i=j then 1 else 0 := by
  rw [frame_orthogonal,Quaternion.normSq_eq_norm_mul_self,hq,one_mul]
theorem frame_fderiv (i : Fin 3) (q v : H) : fderiv ℝ (frame i) q v=v*axis i := by
  let f := (ContinuousLinearMap.mul ℝ H).flip (axis i)
  have hf : frame i = f := rfl
  rw [hf,f.hasFDerivAt.fderiv];rfl
theorem ambient_frame_deriv (i j : Fin 3) (q : H) :
    fderiv ℝ (frame j) q (frame i q) = (if i=j then -q else 0)+
       ∑k : Fin 3,eps i j k • frame k q := by
  rw [frame_fderiv]
  fin_cases i <;> fin_cases j <;> simp [frame,axis,eps,Fin.sum_univ_three,mul_assoc] <;>
    ext <;> simp [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul]
theorem frame_lie_bracket (i j : Fin 3) (q : H) :
    VectorField.lieBracket ℝ (frame i) (frame j) q=∑k : Fin 3,(2*eps i j k) • frame k q := by
  rw [VectorField.lieBracket,ambient_frame_deriv,ambient_frame_deriv]
  fin_cases i <;> fin_cases j <;> simp [eps,Fin.sum_univ_three,two_smul] <;> abel
/-- Orthogonal projection to the tangent plane at a unit quaternion. -/
def tangentProjection (q v : H) : H := v-(inner ℝ q v) • q
/-- Coefficients Γ_ijk=ε_ijk of the induced round Levi–Civita connection in this frame. -/
theorem frame_connection {q : H} (hq : ‖q‖=1) (i j : Fin 3) :
    tangentProjection q (fderiv ℝ (frame j) q (frame i q))=∑k : Fin 3,eps i j k • frame k q := by
  have hqq : inner ℝ q q=1 := by rw [Quaternion.inner_self,Quaternion.normSq_eq_norm_mul_self,hq,one_mul]
  rw [ambient_frame_deriv]
  fin_cases i <;> fin_cases j <;> simp [eps,Fin.sum_univ_three,tangentProjection,hqq,hq,frame_tangent]
#print axioms frame_connection
#print axioms frame_lie_bracket
end AdS4CFT3.OneLoop.Frame
