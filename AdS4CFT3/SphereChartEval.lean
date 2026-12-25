import AdS4CFT3.SphereChartWeights
import AdS4CFT3.PolynomialCurve
import AdS4CFT3.AngularCasimir

/-! # The actual complex-valued spherical Laplacian on polynomial modes
Real-parameter derivatives, here of complex-valued functions, implement the
complexification of the geometric divergence-form Laplacian. The real and
imaginary parts give the physical real scalar polarizations. -/
noncomputable section
namespace AdS4CFT3.SphereChartGeneral
open MvPolynomial FluxForms ProductCurvature

theorem orthogonal_rows {n} (y : Coord n) (i j : Fin (n+1)) :
    ∑ a, Q y i a*Q y j a = δ i j := by
  let M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of (Q y)
  have hc : M.transpose * M = 1 := by
    ext a b; exact orthogonal_columns y a b
  have hr : M*M.transpose=1 := mul_eq_one_comm.mp hc
  exact congrArg (fun A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ => A i j) hr

theorem position_unit {n} (y : Coord n) : ∑ a, position y a^2 = 1 := by
  simpa only [position,pow_two,δ,eq_self,ite_true] using orthogonal_rows y 0 0

theorem induced_coordinate_metric {n} (y : Coord n) (i j : Fin n) :
    ∑ a, tangent y i a*tangent y j a = B y^2*δ i j := by
  have h := orthogonal_rows y i.succ j.succ
  have he : δ i.succ j.succ = δ i j := by simp [δ]
  rw [he] at h
  rw [← h,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _; unfold tangent;ring

def directionalC {n} (u : Coord n → ℂ) (y : Coord n) (i : Fin n) : ℂ :=
  deriv (fun t => u (shift y i t)) 0

def lapC {m} (u : Coord (m+2) → ℂ) (y : Coord (m+2)) : ℂ :=
  (∑ i, directionalC (fun z => (B z^m : ℝ)*directionalC u z i) y i)/(B y^(m+2) : ℝ)

def restrict {n} (p : AngularCasimir.P (Fin (n+1))) (y : Coord n) : ℂ :=
  eval (fun a => (position y a : ℂ)) p

theorem restrict_direction {n} (p : AngularCasimir.P (Fin (n+1))) (y : Coord n) (i : Fin n) :
    HasDerivAt (fun t => restrict p (shift y i t))
      (∑ a, (tangent y i a : ℂ)*restrict (pderiv a p) y) 0 := by
  have h := PolynomialCurve.eval_curve_deriv p (fun a t => (position (shift y i t) a : ℂ))
    (fun a => (tangent y i a : ℂ)) 0 (fun a => (position_direction y i a).ofReal_comp)
  simpa only [restrict,shift_at_zero] using h

theorem weighted_restrict {m} (p : AngularCasimir.P (Fin ((m+2)+1))) (y : Coord (m+2)) (i : Fin (m+2)) :
    (B y^m : ℝ)*directionalC (restrict p) y i = ∑ a, (weight y i a : ℂ)*restrict (pderiv a p) y := by
  rw [show directionalC (restrict p) y i = _ from (restrict_direction p y i).deriv, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  simp only [weight,Complex.ofReal_mul]; ring

theorem weighted_restrict_direction {m} (p : AngularCasimir.P (Fin ((m+2)+1))) (y : Coord (m+2)) (i : Fin (m+2)) :
    HasDerivAt (fun t => (B (shift y i t)^m : ℝ)*directionalC (restrict p) (shift y i t) i)
      (∑ a, ((dweight y i a : ℂ) * restrict (pderiv a p) y +
        (weight y i a : ℂ) * ∑ b, (tangent y i b : ℂ)*restrict (pderiv b (pderiv a p)) y)) 0 := by
  simp_rw [weighted_restrict]
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun a (_ : a ∈ (Finset.univ : Finset (Fin ((m+2)+1)))) =>
    (weight_hasDerivAt y i a).ofReal_comp.fun_mul (restrict_direction (pderiv a p) y i))
  simpa only [shift_at_zero] using h

theorem mean_contraction {m} (y : Coord (m+2)) (g : Fin ((m+2)+1) → ℂ) :
    ∑ i, ∑ a, (dweight y i a : ℂ)*g a =
     (B y^(m+2) : ℝ) * (-((m+2 : ℕ):ℂ)* ∑ a, (position y a : ℂ)*g a) := by
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← Complex.ofReal_sum,weight_divergence,Complex.ofReal_mul,Complex.ofReal_neg,
    Complex.ofReal_natCast,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _;ring

theorem hess_contraction {m} (y : Coord (m+2)) (H : Fin ((m+2)+1) → Fin ((m+2)+1) → ℂ) :
    ∑ i, ∑ a, (weight y i a : ℂ)*(∑ b, (tangent y i b : ℂ)*H a b) =
    (B y^(m+2) : ℝ)* ∑ a, ∑ b, ((δ a b-position y a*position y b : ℝ):ℂ)*H a b := by
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  have he : (∑ i : Fin (m+2), (weight y i a : ℂ)*((tangent y i b : ℂ)*H a b)) =
      (B y^m : ℝ) * ((∑ i : Fin (m+2), tangent y i a*tangent y i b : ℝ) : ℂ) * H a b := by
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum,Finset.sum_mul,weight,Complex.ofReal_mul]
    apply Finset.sum_congr rfl; intro i _;ring
  rw [he,tangent_completeness,pow_add];push_cast;ring

/-- Exact ambient-gradient/Hessian representation at all stereographic points;
the next step compares this expression with an independently defined Casimir. -/
theorem geometric_hessian {m} (p : AngularCasimir.P (Fin ((m+2)+1))) (y : Coord (m+2)) :
    lapC (restrict p) y =
     -((m+2 : ℕ):ℂ)*(∑ a, (position y a : ℂ)*restrict (pderiv a p) y) +
       ∑ a, ∑ b, ((δ a b-position y a*position y b : ℝ):ℂ)*restrict (pderiv b (pderiv a p)) y := by
  have h (i : Fin (m+2)) :
      directionalC (fun z => (B z^m : ℝ)*directionalC (restrict p) z i) y i = _ :=
    (weighted_restrict_direction p y i).deriv
  simp only [lapC,h,Finset.sum_add_distrib,mean_contraction,hess_contraction]
  have hn : (B y^(m+2) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero _ (B_pos y).ne'
  push_cast
  field_simp

end AdS4CFT3.SphereChartGeneral
