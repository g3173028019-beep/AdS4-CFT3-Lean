import AdS4CFT3.RoundThreeFrame
import Mathlib.LinearAlgebra.Matrix.Notation
/-! # Actual spin-connection endomorphism of the round quaternion 3-sphere -/
noncomputable section
namespace AdS4CFT3.OneLoop.Frame
open Matrix Quaternion
open scoped Quaternion RealInnerProductSpace
/-- Real connection coefficients of the induced metric, defined by orthogonal projection. -/
def gamma (q : H) (i j k : Fin 3) : ℝ :=
  inner ℝ (tangentProjection q (fderiv ℝ (frame j) q (frame i q))) (frame k q)
theorem gamma_eps {q : H} (hq : ‖q‖=1) (i j k : Fin 3) : gamma q i j k=eps i j k := by
  unfold gamma
  rw [frame_connection hq,sum_inner]
  simp [real_inner_smul_left,frame_orthonormal hq]
/-- Oriented complex Clifford module c_i=iσ_i, c₁c₂c₃=1. -/
def clif : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0,Complex.I; Complex.I,0], !![0,1; -1,0], !![Complex.I,0; 0,-Complex.I]]
theorem clif_anticomm (i j : Fin 3) :
    clif i * clif j+clif j * clif i=(if i=j then (-2:ℂ) else 0) • 1 := by
  ext a b;fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [clif,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Complex.I_sq]
/-- The zero-order term of Σ cᵢ ∇ᵢ, from the Christoffel coefficients. -/
def spinConnection (q : H) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑i : Fin 3,∑j : Fin 3,∑k : Fin 3,((gamma q i j k:ℂ)/4) • (clif i*clif j*clif k)
theorem round_spin_connection {q : H} (hq : ‖q‖=1) :
    spinConnection q=(3/2:ℂ) • 1 := by
  unfold spinConnection;simp_rw [gamma_eps hq]
  ext a b;fin_cases a <;> fin_cases b <;>
    norm_num [eps,Fin.sum_univ_three,clif,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Complex.I_sq]
#print axioms round_spin_connection
end AdS4CFT3.OneLoop.Frame
