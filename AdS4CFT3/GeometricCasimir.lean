import AdS4CFT3.SphereChartEval

/-! # The geometric Laplace–Beltrami operator equals minus the rotation Casimir
in every sphere dimension n≥2. This is operator equality on arbitrary
polynomials, proved from real stereographic derivatives, not just a match
between eigenvalue formulas. -/
noncomputable section
namespace AdS4CFT3.SphereChartGeneral
open MvPolynomial AngularCasimir FluxForms ProductCurvature

/-- Expose the divergence half of the double rotation sum before evaluating it. -/
theorem neg_casimir_first {ι : Type*} [Fintype ι] (p : P ι) :
    -sphereCasimir p = ∑ i, X i * ∑ j, pderiv j (planeRotation i j p) := by
  let T (i j : ι) := X i*pderiv j (planeRotation i j p)
  have hs (i j : ι) : planeRotation i j (planeRotation i j p) = T i j + T j i := by
    have hj : planeRotation j i p = -planeRotation i j p := by simp [planeRotation]
    change _ - _ = _ + X j * pderiv i (planeRotation j i p)
    rw [hj,map_neg,mul_neg,sub_eq_add_neg]
  have ht : (∑ i, ∑ j, planeRotation i j (planeRotation i j p)) =
      (∑ i, ∑ j, T i j)+(∑ i, ∑ j, T i j) := by
    simp_rw [hs,Finset.sum_add_distrib];exact congrArg (_+·) Finset.sum_comm
  have half : (2:P ι)*C (1/2:ℂ)=1 := by
    rw [← show C (2:ℂ) = (2:P ι) from map_ofNat _ _,←map_mul]; norm_num
  unfold sphereCasimir
  rw [ht,neg_neg]
  simp only [Finset.mul_sum]
  change C (1/2:ℂ)*((∑ i, ∑ j, T i j)+(∑ i, ∑ j, T i j)) = ∑ i, ∑ j, T i j
  linear_combination (∑ i, ∑ j, T i j)*half

private theorem hessian_trace {n} (y : Coord n) (H : Fin (n+1) → Fin (n+1) → ℂ) :
    ∑ a, ∑ b, ((δ a b-position y a*position y b : ℝ):ℂ)*H a b =
    (∑ a, H a a) - ∑ a, (position y a : ℂ)*∑ b, (position y b : ℂ)*H a b := by
  have hv (a) : ∑ b, ((δ a b : ℝ):ℂ)*H a b = H a a := by
    simp [δ,apply_ite,ite_mul]
  simp only [Complex.ofReal_sub,Complex.ofReal_mul,sub_mul,Finset.sum_sub_distrib,hv,Finset.mul_sum,mul_assoc]

private theorem eval_trace {n} (y : Coord n) (g : Fin (n+1) → ℂ) (H : Fin (n+1) → Fin (n+1) → ℂ) :
    (∑ a, (position y a : ℂ)*(g a+(position y a : ℂ)*(∑ b,H b b)-
        (((n+1 : ℕ):ℂ)*g a + ∑ b, (position y b : ℂ)*H a b))) =
     -(n:ℂ)*(∑ a,(position y a : ℂ)*g a) + (∑ a,H a a) -
        ∑ a, (position y a : ℂ)*∑ b, (position y b : ℂ)*H a b := by
  let N (a) : ℂ := position y a
  have hu : (∑ a, N a^2)=1 := by
    dsimp only [N]; exact_mod_cast position_unit y
  have h (a) : N a*(g a+N a*(∑ b,H b b)-(((n+1:ℕ):ℂ)*g a+∑ b,N b*H a b)) =
      -(n:ℂ)*(N a*g a) + N a^2*(∑ b,H b b)-N a*(∑ b,N b*H a b) := by push_cast;ring
  change (∑ a, N a*(g a+N a*(∑ b,H b b)-(((n+1:ℕ):ℂ)*g a+∑ b,N b*H a b))) = _
  simp only [h,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,hu,one_mul]
  rfl

theorem laplace_eq_neg_casimir {m} (p : P (Fin ((m+2)+1))) (y : Coord (m+2)) :
    lapC (restrict p) y = -restrict (sphereCasimir p) y := by
  let g a := restrict (pderiv a p) y
  let H a b := restrict (pderiv b (pderiv a p)) y
  have h := congrArg (fun q : P (Fin ((m+2)+1)) => restrict q y) (neg_casimir_first p)
  simp only [restrict,map_neg,map_sum,map_mul,eval_X,sum_div_rotation,map_add,map_sub,
    flatLaplacian,map_natCast,Fintype.card_fin] at h
  change -restrict (sphereCasimir p) y =
      ∑ a, (position y a : ℂ)*(g a+(position y a : ℂ)*(∑ b,H b b) -
        ((((m+2)+1:ℕ):ℂ)*g a + ∑ b,(position y b : ℂ)*H a b)) at h
  rw [h,eval_trace,geometric_hessian,hessian_trace]
  dsimp only [g,H];ring

/-- Actual eigen-equation with no eigenvalue hypothesis: homogeneous and
flat-harmonic are purely polynomial, and all chart derivatives are taken. -/
theorem geometric_harmonic_eigen {m} (d : ℕ) (p : P (Fin ((m+2)+1)))
    (hh : flatLaplacian p=0) (hd : p.IsHomogeneous d) (y : Coord (m+2)) :
    lapC (restrict p) y = -((d:ℂ)*((d:ℂ)+(m+2)-1))*restrict p y := by
  rw [laplace_eq_neg_casimir,AngularCasimir.sphereCasimir_harmonic_homogeneous d p hh hd]
  simp only [restrict,map_mul,map_add,map_sub,map_natCast,map_ofNat,Fintype.card_fin]
  push_cast;ring

end AdS4CFT3.SphereChartGeneral
