import AdS4CFT3.SphereChartGeneral

/-! Coordinate divergence of the geometric tangent lifts in every sphere
dimension n=m+2. With g=B²δ its densitized inverse metric is Bᵐδ; the
computed mean-curvature vector is −nX with the geometric (negative-spectrum)
Laplacian convention.
-/
noncomputable section
namespace AdS4CFT3.SphereChartGeneral
open FluxForms ProductCurvature

def weight {m} (y : Coord (m+2)) (i : Fin (m+2)) (a : Fin ((m+2)+1)) : ℝ := B y^m*tangent y i a

theorem weight_zero {m} (y : Coord (m+2)) (i : Fin (m+2)) :
    weight y i 0 = -(B y^(m+2))*y i := by rw [weight,tangent_zero,pow_add];ring

theorem weight_succ {m} (y : Coord (m+2)) (i j : Fin (m+2)) :
    weight y i j.succ = B y^(m+1)*δ i j - B y^(m+2)*y i*y j := by
  rw [weight,tangent_succ,pow_add,pow_add];ring

theorem Bpow_direction {n} (y : Coord n) (i : Fin n) (e : ℕ) :
    HasDerivAt (fun t => B (shift y i t)^(e+1)) (-(e+1 : ℕ)*B y^(e+2)*y i) 0 := by
  have h := (B_hasDerivAt y i).fun_pow (e+1)
  convert h using 1 <;> first | rfl | (simp only [shift_at_zero,Nat.add_sub_cancel,pow_add,pow_one];ring)

def dweight {m} (y : Coord (m+2)) (i : Fin (m+2)) : Fin ((m+2)+1) → ℝ := Fin.cons
  (((m+2 : ℕ):ℝ)*B y^(m+3)*y i^2 - B y^(m+2))
  (fun j => ((m+2 : ℕ):ℝ)*B y^(m+3)*y i^2*y j - B y^(m+2)*y j -
      ((m+2 : ℕ):ℝ)*B y^(m+2)*y i*δ i j)

theorem weight_hasDerivAt {m} (y : Coord (m+2)) (i : Fin (m+2)) (a : Fin ((m+2)+1)) :
    HasDerivAt (fun t => weight (shift y i t) i a) (dweight y i a) 0 := by
  cases a using Fin.cases with
  | zero =>
    simp only [weight_zero,dweight,Fin.cons_zero]
    have h := (Bpow_direction y i (m+1)).neg.fun_mul (shift_comp_hasDerivAt y i i)
    convert h using 1 <;> first | rfl |
      (simp only [Pi.neg_apply,shift_at_zero,δ,eq_self,ite_true,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat];ring)
  | succ j =>
    simp only [weight_succ,dweight,Fin.cons_succ]
    have h := ((Bpow_direction y i m).mul_const (δ i j)).fun_sub
       (((Bpow_direction y i (m+1)).fun_mul (shift_comp_hasDerivAt y i i)).fun_mul (shift_comp_hasDerivAt y i j))
    convert h using 1 <;> first | rfl |
      (simp only [shift_at_zero,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,show δ i i=1 by simp [δ]];ring)

theorem weight_divergence {m} (y : Coord (m+2)) (a : Fin ((m+2)+1)) :
    ∑ i, dweight y i a = -((m+2 : ℕ):ℝ)*B y^(m+2)*position y a := by
  have hB := B_den y
  have hq : ∑ i : Fin (m+2), y i^2 = q y := rfl
  cases a using Fin.cases with
  | zero =>
    simp only [dweight,Fin.cons_zero,Finset.sum_sub_distrib,← Finset.mul_sum,hq,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,position_zero]
    rw [show m+3=(m+2)+1 by omega,pow_succ]
    linear_combination ((m+2 : ℕ):ℝ)*B y^(m+2)*hB
  | succ j =>
    have hw : ∑ i, y i*δ i j = y j := by simp [δ,mul_ite]
    have h1 : ∑ i : Fin (m+2), ((m+2 : ℕ):ℝ)*B y^(m+3)*y i^2*y j =
      ((m+2 : ℕ):ℝ)*B y^(m+3)*q y*y j := by rw [← Finset.sum_mul,← Finset.mul_sum,hq]
    have h2 : ∑ i : Fin (m+2), ((m+2 : ℕ):ℝ)*B y^(m+2)*y i*δ i j =
      ((m+2 : ℕ):ℝ)*B y^(m+2)*y j := by simp only [mul_assoc,← Finset.mul_sum,hw]
    simp only [dweight,Fin.cons_succ,Finset.sum_sub_distrib,h1,h2,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,position_succ]
    rw [show m+3=(m+2)+1 by omega,pow_succ]
    linear_combination ((m+2 : ℕ):ℝ)*B y^(m+2)*y j*hB

/-- Actual divergence-form geometric sphere operator in dimension n=m+2.
The dense inverse coefficient Bᵐ is derived from g=B²I, not a Casimir. -/
def angularLaplacian {m} (u : Coord (m+2) → ℝ) (y : Coord (m+2)) : ℝ :=
  (∑ i, directional (fun z => B z^m*directional u z i) y i)/B y^(m+2)

theorem coordinate_eigenfunction {m} (y : Coord (m+2)) (a : Fin ((m+2)+1)) :
    angularLaplacian (fun z => position z a) y = -((m+2 : ℕ):ℝ)*position y a := by
  have h1 (z : Coord (m+2)) (i : Fin (m+2)) :
      directional (fun w => position w a) z i = tangent z i a := (position_direction z i a).deriv
  have h2 (i : Fin (m+2)) : directional (fun w => B w^m*tangent w i a) y i = dweight y i a :=
    (weight_hasDerivAt y i a).deriv
  simp only [angularLaplacian,h1,h2,weight_divergence]
  field_simp [(B_pos y).ne']

end AdS4CFT3.SphereChartGeneral
