import AdS4CFT3.Stereographic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Signed Jacobian of the round stereographic chart. Orthogonality alone
only determines its absolute value; we factor the normal/tangent matrix
into two explicit reflections and the positive tangent dilation. -/
noncomputable section
namespace AdS4CFT3.ChartOrientation
open Stereographic
abbrev V := SphereGeometry.E

def lifted (y : Y) : V := Fin.cons 1 y
def factor (y : Y) : ℝ := -2/(1+Stereographic.sq y)

def house (y : Y) : Matrix (Fin 8) (Fin 8) ℝ :=
  1 + Matrix.replicateCol (Unit) (fun i => factor y * lifted y i) * Matrix.replicateRow (Unit) (lifted y)

theorem house_apply (y : Y) (i j : Fin 8) :
    house y i j = (if i=j then 1 else 0)+(factor y*lifted y i)*lifted y j := by
  simp [house,Matrix.mul_apply,Matrix.one_apply]

theorem house_det (y : Y) : (house y).det = -1 := by
  trans 1 + (lifted y) ⬝ᵥ (fun i => factor y * lifted y i)
  · exact Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Unit) (fun i => factor y * lifted y i) (lifted y)
  have hh : (lifted y) ⬝ᵥ (fun i => factor y * lifted y i) = factor y*(1+Stereographic.sq y) := by
    unfold dotProduct; rw [Fin.sum_univ_succ]
    simp only [lifted,Fin.cons_zero,Fin.cons_succ,one_mul,mul_one]
    rw [mul_add,mul_one]
    congr 1
    simp only [Stereographic.sq,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [hh,factor]; field_simp [(denom_pos y).ne']; ring

def unit (i : Fin 7) : Y := fun j => if i=j then 1 else 0

theorem bil_unit (y : Y) (j : Fin 7) : bil y (unit j) = y j := by simp [bil,unit,mul_ite]

/-- Rows: unit outward normal, then the seven actual coordinate tangents. -/
def chartJac (R : ℝ) (y : Y) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of (Fin.cons (fun j => embed R y j/R) (fun i => tangent R y (unit i)))

def rowFactor (R : ℝ) (y : Y) : V := Fin.cons (-1) (fun _ => scale R y)

private theorem zns {n : ℕ} (j : Fin n) : (0 : Fin (n+1)) ≠ j.succ := (Fin.succ_ne_zero j).symm

set_option maxRecDepth 1800 in
theorem chart_factor (R : ℝ) (hR : R ≠ 0) (y : Y) : chartJac R y =
    Matrix.of (fun i j => rowFactor R y i * house y i j) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [chartJac,rowFactor,house_apply,Matrix.of_apply,Fin.cons_zero,Fin.cons_succ,
      embed,tangent,scaleTangent,bil_unit,scale_eq,factor,lifted,unit,
      Fin.succ_inj,Fin.succ_ne_zero,zns,ite_true,ite_false,eq_self]
  all_goals first | (split <;> field_simp [hR,(denom_pos y).ne'] <;> ring) |
    (field_simp [hR,(denom_pos y).ne'] <;> ring)

theorem chart_oriented_density (R : ℝ) (hR : R ≠ 0) (y : Y) :
    (chartJac R y).det = scale R y^7 := by
  rw [chart_factor R hR, Matrix.det_mul_column, house_det]
  unfold rowFactor
  rw [Fin.prod_univ_succ]; simp

end AdS4CFT3.ChartOrientation
