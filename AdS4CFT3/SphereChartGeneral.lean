import AdS4CFT3.ProductWave
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! # Dimension-generic spherical stereographic angular differential calculus
B=2/(1+|y|²). The (n+1)×(n+1) orthonormal matrix formed by the unit normal and
B⁻¹ times coordinate tangents is a row reflection of I−Bwwᵀ, w=(1,y). We
prove its completeness by a finite contraction in arbitrary dimension.
-/
noncomputable section
namespace AdS4CFT3.SphereChartGeneral
open ProductCurvature FluxForms

def q {n} (y : Coord n) : ℝ := ∑ i, y i^2
def B {n} (y : Coord n) : ℝ := 2/(1+q y)
def w {n} (y : Coord n) : Coord (n+1) := Fin.cons 1 y
theorem pos {n} (y : Coord n) : 0 < 1 + q y := by unfold q; positivity
theorem B_pos {n} (y : Coord n) : 0 < B y := div_pos (by norm_num) (pos y)
theorem B_den {n} (y : Coord n) : B y*(1+q y)=2 := by rw [B]; field_simp [(pos y).ne']

def δ {n} (i j : Fin n) : ℝ := if i=j then 1 else 0
def parityRow {n} (i : Fin (n+1)) : ℝ := if i=0 then -1 else 1
def Q {n} (y : Coord n) (i j : Fin (n+1)) : ℝ := parityRow i*(δ i j-B y*w y i*w y j)
def position {n} (y : Coord n) (j : Fin (n+1)) : ℝ := Q y 0 j
def tangent {n} (y : Coord n) (i : Fin n) (j : Fin (n+1)) : ℝ := B y*Q y i.succ j

theorem position_zero {n} (y : Coord n) : position y 0 = B y-1 := by simp [position,Q,parityRow,δ,w]
theorem position_succ {n} (y : Coord n) (j : Fin n) : position y j.succ = B y*y j := by
  simp [position,Q,parityRow,δ,w,(Fin.succ_ne_zero j).symm]
theorem tangent_zero {n} (y : Coord n) (i : Fin n) : tangent y i 0 = -(B y^2)*y i := by
  simp [tangent,Q,parityRow,δ,w,Fin.succ_ne_zero];ring
theorem tangent_succ {n} (y : Coord n) (i j : Fin n) :
    tangent y i j.succ = B y*δ i j - B y^2*y i*y j := by
  by_cases h : i=j <;> simp [tangent,Q,parityRow,δ,w,Fin.succ_ne_zero,h] <;> ring

private theorem parity_sq {n} (i : Fin (n+1)) : parityRow i * parityRow i=1 := by
  by_cases h : i=0 <;> simp [parityRow,h]

private theorem delta_sum {n} (a b : Fin n) : ∑ i : Fin n, δ i a * δ i b = δ a b := by
  simp [δ,eq_comm]

private theorem delta_weight {n} (a : Fin n) (f : Fin n → ℝ) : ∑ i, δ i a*f i = f a := by
  simp [δ,ite_mul]

private theorem w_sq {n} (y : Coord n) : ∑ i : Fin (n+1), (w y i)^2 = 1+q y := by
  rw [Fin.sum_univ_succ]; simp [q,w]

theorem orthogonal_columns {n} (y : Coord n) (a b : Fin (n+1)) :
    ∑ i, Q y i a * Q y i b = δ a b := by
  let C := B y
  let W := w y
  have row (i) : Q y i a*Q y i b =
       δ i a*δ i b - (C*W b)*(δ i a*W i) - (C*W a)*(δ i b*W i) +
       (C^2*W a*W b)*W i^2 := by
    calc
      _ = (parityRow i*parityRow i)*((δ i a-C*W i*W a)*(δ i b-C*W i*W b)) := by unfold Q; dsimp [C,W]; ring
      _ = _ := by rw [parity_sq,one_mul];ring
  simp only [row,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,delta_sum,delta_weight]
  have hd := B_den y
  change _ - _ - _ + _* (∑ i, w y i^2) = _
  rw [w_sq]
  dsimp only [C,W]
  linear_combination B y*w y a*w y b*hd

/-- Completeness sum, supplying the orthogonal tangent projector in ambient coordinates. -/
theorem tangent_completeness {n} (y : Coord n) (a b : Fin (n+1)) :
    ∑ i : Fin n, tangent y i a*tangent y i b = B y^2*(δ a b-position y a*position y b) := by
  have h := orthogonal_columns y a b
  rw [Fin.sum_univ_succ] at h
  have hr : ∑ i : Fin n, tangent y i a*tangent y i b =
      B y^2 * ∑ i : Fin n, Q y i.succ a*Q y i.succ b := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
    unfold tangent;ring
  rw [hr]
  unfold position; linear_combination B y^2*h

theorem shift_at_zero {n} (y : Coord n) (i : Fin n) : shift y i 0=y := by
  funext j; simp [shift]

theorem shift_comp_hasDerivAt {n} (y : Coord n) (i j : Fin n) :
    HasDerivAt (fun t => shift y i t j) (δ i j) 0 := by
  by_cases h : i=j
  · subst j; simpa [shift,δ] using (hasDerivAt_id' (0:ℝ)).const_add (y i)
  · simpa [shift,δ,h] using hasDerivAt_const (0:ℝ) (y j)

theorem B_hasDerivAt {n} (y : Coord n) (i : Fin n) :
    HasDerivAt (fun t => B (shift y i t)) (-(B y)^2*y i) 0 := by
  have hq : HasDerivAt (fun t => q (shift y i t)) (2*y i) 0 := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) =>
      (shift_comp_hasDerivAt y i j).fun_pow 2)
    convert h using 1 <;> first | rfl | (simp [shift_at_zero,δ,mul_ite])
  have hh := (hasDerivAt_const (0:ℝ) 2).fun_div (hq.const_add 1) (by simpa [shift_at_zero] using (pos y).ne')
  convert hh using 1 <;> first | rfl | (simp only [B,shift_at_zero,zero_mul,zero_sub]; field_simp [(pos y).ne'] <;> ring)

theorem position_direction {n} (y : Coord n) (i : Fin n) (a : Fin (n+1)) :
    HasDerivAt (fun t => position (shift y i t) a) (tangent y i a) 0 := by
  cases a using Fin.cases with
  | zero => simpa only [position_zero,tangent_zero] using (B_hasDerivAt y i).sub_const 1
  | succ j =>
    have hh := (B_hasDerivAt y i).fun_mul (shift_comp_hasDerivAt y i j)
    simp only [position_succ,tangent_succ,shift_at_zero] at *
    convert hh using 1; ring

end AdS4CFT3.SphereChartGeneral
