import AdS4CFT3.QuantumGas

/-! # The full two-species Cauchy alternant of the original ABJM matrix model
No distinctness assumption: collisions are covered by the polynomial identity.
-/
noncomputable section
namespace AdS4CFT3.Oscillatory
open AdS4CFT3.QuantumGas
def hyperRatio {n : ℕ} (μ ν : Fin n → ℝ) : ℝ :=
  pairProd (fun i j => 2*Real.sinh ((μ j-μ i)/2)) *
  pairProd (fun i j => 2*Real.sinh ((ν j-ν i)/2)) *
  ∏ i, ∏ j, boltz (μ i-ν j)
def hyperMatrix {n : ℕ} (μ ν : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => boltz (μ i-ν j)
private def nodeH (x : ℝ) := Real.exp (x/2)
private theorem sinh_entry (x y : ℝ) :
    2*Real.sinh ((y-x)/2)=(nodeH y^2-nodeH x^2)/(nodeH x*nodeH y) := by
  unfold nodeH
  rw [show (y-x)/2=y/2-x/2 by ring,Real.sinh_eq,neg_sub,Real.exp_sub,Real.exp_sub]
  have hx := Real.exp_pos (x/2)
  have hy := Real.exp_pos (y/2)
  field_simp
private theorem boltz_entry (x y : ℝ) :
    boltz (x-y)=(nodeH x*nodeH y)/(nodeH x^2+nodeH y^2) := by
  unfold boltz nodeH
  rw [show (x-y)/2=x/2-y/2 by ring,Real.cosh_eq,neg_sub,Real.exp_sub,Real.exp_sub]
  have hx := Real.exp_pos (x/2)
  have hy := Real.exp_pos (y/2)
  field_simp
private theorem pair_step {n : ℕ} (f : Fin (n+1) → Fin (n+1) → ℝ) :
    pairProd f = (∏ j : Fin n, f 0 j.succ)*pairProd (fun i j : Fin n => f i.succ j.succ) := by
  unfold pairProd;rw [Fin.prod_univ_succ]
  simp only [Finset.prod_filter,Fin.prod_univ_succ,lt_irrefl,Fin.not_lt_zero,↓reduceIte,
    Fin.succ_pos,Fin.succ_lt_succ_iff,one_mul]
private theorem pair_nodes {n : ℕ} (u : Fin n → ℝ) :
    pairProd (fun i j => u i*u j) * (∏i,u i) = (∏i,u i)^n := by
  induction n with
  | zero => simp [pairProd]
  | succ n ih =>
    rw [pair_step,Fin.prod_univ_succ, Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,mul_pow,pow_succ,pow_succ]
    have h := ih (fun i : Fin n => u i.succ)
    linear_combination (u 0^n*u 0*(∏i:Fin n,u i.succ))*h
private theorem full_nodes {n : ℕ} (u v : Fin n → ℝ) :
    (∏i,∏j,u i*v j) = (∏i,u i)^n*(∏i,v i)^n := by
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.prod_pow]

set_option maxHeartbeats 800000 in
theorem hyperbolic_cauchy {n : ℕ} (μ ν : Fin n → ℝ) :
    (hyperMatrix μ ν).det = hyperRatio μ ν := by
  let u (i : Fin n) := nodeH (μ i)
  let v (i : Fin n) := nodeH (ν i)
  let x (i : Fin n) := u i ^ 2
  let y (i : Fin n) := v i ^ 2
  have hu (i : Fin n) : 0<u i := Real.exp_pos _
  have hv (i : Fin n) : 0<v i := Real.exp_pos _
  have hxy (i j : Fin n) : 0<x i+y j := add_pos (sq_pos_of_pos (hu i)) (sq_pos_of_pos (hv j))
  have hm : hyperMatrix μ ν = Matrix.diagonal u*Cauchy.ordCauchyMatrix x y*Matrix.diagonal v := by
    ext i j
    simp only [hyperMatrix,Cauchy.ordCauchyMatrix,Matrix.mul_diagonal,Matrix.diagonal_mul,
      Matrix.of_apply,boltz_entry]
    unfold u v x y; ring
  rw [hm,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal,
    Cauchy.det_ordCauchyMatrix_div _ _ (fun i j => (hxy i j).ne'),hyperRatio]
  simp_rw [sinh_entry,boltz_entry]
  change (∏i,u i)*(pairProd (fun i j => x j-x i)*pairProd (fun i j => y j-y i)/
    (∏i,∏j,(x i+y j)))*(∏i,v i) =
    pairProd (fun i j => (x j-x i)/(u i*u j)) * pairProd (fun i j => (y j-y i)/(v i*v j)) *
      ∏i,∏j,(u i*v j)/(x i+y j)
  have hpdiv (f g : Fin n → Fin n → ℝ) :
      pairProd (fun i j => f i j/g i j) = pairProd f / pairProd g := by
    simp [pairProd,Finset.prod_div_distrib]
  rw [hpdiv,hpdiv]
  simp only [Finset.prod_div_distrib]
  rw [full_nodes,←pair_nodes u,←pair_nodes v]
  have hpu : 0<pairProd (fun i j => u i*u j) :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => mul_pos (hu i) (hu j)
  have hpv : 0<pairProd (fun i j => v i*v j) :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => mul_pos (hv i) (hv j)
  have hden : 0<∏i,∏j,(x i+y j) :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => hxy i j
  field_simp
#print axioms hyperbolic_cauchy
end AdS4CFT3.Oscillatory
