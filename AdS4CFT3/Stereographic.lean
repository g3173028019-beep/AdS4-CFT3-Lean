import AdS4CFT3.FluxForms
import AdS4CFT3.SphereGeometry

/-! Stereographic coordinates on the actual round sphere in dimension eight.
The radius-R metric volume factor in the internal Freund–Rubin form is not
taken from a table: the embedding and its derivation give B² δ with
B=2R/(1+|y|²). -/
noncomputable section
namespace AdS4CFT3.Stereographic
open FluxForms
abbrev Y := Coord 7

def bil (x y : Y) : ℝ := ∑ j, x j*y j
def sq (y : Y) : ℝ := ∑ j, y j^2

theorem bil_self (y : Y) : bil y y = sq y := by simp [bil,sq,pow_two]
theorem bil_comm (y u : Y) : bil y u = bil u y := by simp [bil,mul_comm]
theorem denom_pos (y : Y) : 0 < 1+sq y := internal_den_pos y

def scale (R : ℝ) (y : Y) : ℝ := internalScale R y

theorem scale_eq (R : ℝ) (y : Y) : scale R y = 2*R/(1+sq y) := rfl

def scaleTangent (R : ℝ) (y u : Y) : ℝ := -(2*scale R y * bil y u)/(1+sq y)

def embed (R : ℝ) (y : Y) : SphereGeometry.E :=
  Fin.cons (scale R y-R) (fun j => scale R y * y j)

def tangent (R : ℝ) (y u : Y) : SphereGeometry.E :=
  Fin.cons (scaleTangent R y u) (fun j => scaleTangent R y u*y j + scale R y*u j)

theorem sphere_constraint (R : ℝ) (y : Y) : SphereGeometry.dot (embed R y) (embed R y) = R^2 := by
  unfold SphereGeometry.dot; rw [Fin.sum_univ_succ]; simp only [embed,Fin.cons_zero,Fin.cons_succ]
  have h : (∑ j : Fin 7, scale R y*y j*(scale R y*y j)) = scale R y^2 * sq y := by
    simp only [sq,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [h,scale_eq]
  field_simp [(denom_pos y).ne']; ring

theorem scale_hasDerivAt {y : ℝ → Y} {u : Y} {t : ℝ} (R : ℝ) (hy : HasDerivAt y u t) :
    HasDerivAt (fun s => scale R (y s)) (scaleTangent R (y t) u) t := by
  have hd : HasDerivAt (fun s => sq (y s)) (2*bil (y t) u) t := by
    have hh := HasDerivAt.fun_sum (u := Finset.univ)
      (fun j (_ : j ∈ (Finset.univ : Finset (Fin 7))) => (hasDerivAt_pi.mp hy j).fun_pow 2)
    convert hh using 1 <;> first | rfl | (simp [bil,Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring)
  have hh := (hasDerivAt_const t (2*R)).fun_div (hd.const_add 1) (denom_pos (y t)).ne'
  convert hh using 1 <;> first | rfl | (rw [scaleTangent,scale_eq]; field_simp [(denom_pos (y t)).ne']; ring)

theorem embed_hasDerivAt {y : ℝ → Y} {u : Y} {t : ℝ} (R : ℝ) (hy : HasDerivAt y u t) :
    HasDerivAt (fun s => embed R (y s)) (tangent R (y t) u) t := by
  have hb := scale_hasDerivAt R hy
  apply hasDerivAt_pi.mpr; intro i; cases i using Fin.cases with
  | zero => simpa [embed,tangent] using hb.sub_const R
  | succ i => simpa [embed,tangent] using hb.fun_mul (hasDerivAt_pi.mp hy i)

theorem tangent_metric (R : ℝ) (y u v : Y) :
    SphereGeometry.dot (tangent R y u) (tangent R y v) = internalScale R y^2 * bil u v := by
  let B := scale R y
  let D := scaleTangent R y
  change SphereGeometry.dot (tangent R y u) (tangent R y v) = B^2 * bil u v
  unfold SphereGeometry.dot; rw [Fin.sum_univ_succ]; simp only [tangent,Fin.cons_zero,Fin.cons_succ]
  change D u*D v + ∑ j, (D u*y j+B*u j)*(D v*y j+B*v j) = B^2*bil u v
  have h : (∑ j : Fin 7, (D u*y j+B*u j)*(D v*y j+B*v j)) =
      D u*D v*sq y + D u*B*bil y v+B*D v*bil u y+B^2*bil u v := by
    simp only [bil,sq,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [h,bil_comm u y]
  change _ + (-(2*B*bil y u)/(1+sq y) * (-(2*B*bil y v)/(1+sq y)) * sq y + _ + _ + _) = _
  dsimp only [D,scaleTangent]
  change _ = (scale R y)^2*bil u v
  dsimp only [B]
  field_simp [(denom_pos y).ne']; ring

end AdS4CFT3.Stereographic
