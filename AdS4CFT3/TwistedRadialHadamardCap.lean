import AdS4CFT3.TwistedRadialMixedEnvelope
/-!
# Local diagonal control instead of a worst-site norm

One large local interaction should not be charged to all N modes.
We normalize an arbitrary real positive definite matrix by its exact
diagonal and prove Hadamard's determinant inequality from the spectral
theorem and log x ≤ x−1. This gives a product of individual Schur
diagonal costs, with **no factorial or rank loss**. Each diagonal is
then bounded by its own microscopic drift row.
-/
noncomputable section
namespace AdS4CFT3.Twisted.RadialPinning
open Matrix Finset Real CollectiveCompliance
open scoped Matrix

theorem trace_zero_log_budget {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.PosDef)
    (trace : T.trace≤N) : T.det≤1 := by
  apply (Real.log_nonpos_iff hT.det_pos.le).mp
  have factor : T.det=∏ i,hT.isHermitian.eigenvalues i := by simpa using hT.isHermitian.det_eq_prod_eigenvalues
  rw [factor, Real.log_prod (fun i _ => (hT.eigenvalues_pos i).ne')]
  have tr : (∑ i,hT.isHermitian.eigenvalues i) ≤ (N:ℝ) := by
    have e : T.trace=∑ i,hT.isHermitian.eigenvalues i := by simpa using hT.isHermitian.trace_eq_sum_eigenvalues
    rwa [←e]
  calc
    _ ≤ ∑ i,(hT.isHermitian.eigenvalues i-1) :=
      sum_le_sum (fun i _ => Real.log_le_sub_one_of_pos (hT.eigenvalues_pos i))
    _ ≤ 0 := by rw [sum_sub_distrib];simpa using sub_nonpos.mpr tr

def inverseRootDiag {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  diagonal (fun i => (Real.sqrt (S i i))⁻¹)

theorem hadamard_positive_det {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) (hs : S.PosDef) :
    S.det ≤ ∏ i,S i i := by
  let Z := inverseRootDiag S
  have pos (i : Fin N) : 0<S i i := hs.diag_pos
  have root (i : Fin N) : 0<Real.sqrt (S i i) := Real.sqrt_pos.mpr (pos i)
  have Znz : Z.det≠0 := by
    rw [show Z=inverseRootDiag S from rfl,inverseRootDiag,det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => inv_ne_zero (root i).ne')
  let T := Z*S*Z
  have herm : Zᴴ=Z := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.diagonal_transpose _
  have hT : T.PosDef := by
    change (Z*S*Z).PosDef
    have e := hs.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_det_ne_zero Znz)
    rwa [herm] at e
  have diag (i : Fin N) : T i i=1 := by
    simp only [T,Z,inverseRootDiag,diagonal_mul,mul_diagonal]
    rw [←Real.sq_sqrt (pos i).le]
    simp [Real.sqrt_sq (root i).le,(root i).ne',pow_two,mul_assoc]
  have tr : T.trace=N := by simp [Matrix.trace,Matrix.diag_apply,diag]
  have le := trace_zero_log_budget T hT tr.le
  have hprod : 0 < ∏ i,S i i := prod_pos (fun i _ => pos i)
  have fac : T.det*(∏ i,S i i)=S.det := by
    have square : Z.det^2=(∏ i,S i i)⁻¹ := by
      simp only [Z,inverseRootDiag,det_diagonal,←Finset.prod_pow,inv_pow,
        Real.sq_sqrt (pos _).le,Finset.prod_inv_distrib]
    calc
      _ = Z.det^2*(∏ i,S i i)*S.det := by dsimp [T];rw [det_mul,det_mul];ring
      _ = _ := by rw [square,inv_mul_cancel₀ hprod.ne',one_mul]
  exact fac ▸ (by simpa using mul_le_mul_of_nonneg_right le hprod.le)

theorem single_diagonal_cap {N : ℕ} (L B A : Matrix (Fin N) (Fin N) ℝ) (hA : A.PosDef)
    {u : ℝ} (hu : 0<u) (floor : ∀ z,u*sqMass z≤energy A z) (i : Fin N) :
    schur L B A i i ≤ L i i+(∑ j,B i j^2)/u := by
  let e : Fin N→ℝ := Pi.single i 1
  have h := angular_floor_upper A hA hu floor (B.transpose *ᵥ e)
  have E := schur_energy L B A e
  have diag (M : Matrix (Fin N) (Fin N) ℝ) : energy M e=M i i := by
    simp [energy,e]
  rw [diag,diag] at E
  rw [E]
  exact add_le_add le_rfl (by simpa [sqMass,e] using h)

theorem individual_row_drift {N : ℕ} (k : ℝ) (R : Matrix (Fin N) (Fin N) ℝ)
    (i : Fin N) {M : ℝ} (hM : 0≤M) (row : ∀ j,|R i j|≤M) (j : Fin N) :
    |drift k R i j|≤driftCap N k M := by
  have z := (abs_sum_le_sum_abs (fun j=> R i j) univ).trans
    (sum_le_sum (s:=univ) (fun j _ => row j))
  have b : |∑ j,R i j|≤(N:ℝ)*M := by simpa using z
  by_cases eq : i=j
  · subst j
    simp only [drift,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,
      mul_one,diagonal_apply_eq]
    exact (abs_sub _ _).trans ((add_le_add (abs_sub k _) le_rfl).trans
      (add_le_add (add_le_add le_rfl b) (row i)))
  · simp [drift,Matrix.diagonal_apply,Matrix.one_apply,eq]
    exact (row j).trans (by dsimp [driftCap];linarith [abs_nonneg k,mul_nonneg (Nat.cast_nonneg N (α:=ℝ)) hM])

def siteCap (N : ℕ) (k M u : ℝ) : ℝ := (N:ℝ)*M + (N:ℝ)*(driftCap N k M)^2/u

theorem site_cap {N : ℕ} (L R A : Matrix (Fin N) (Fin N) ℝ) (k : ℝ) (hA : A.PosDef)
    {u : ℝ} (hu : 0<u) (floor : ∀ z,u*sqMass z≤energy A z) (i : Fin N)
    {M : ℝ} (hM : 0≤M) (row : ∀ j,|R i j|≤M) (Lcap : L i i≤(N:ℝ)*M) :
    schur L (drift k R) A i i ≤ siteCap N k M u := by
  have sq := sum_le_sum (s:=univ) (fun j _ => pow_le_pow_left₀ (abs_nonneg _)
    (individual_row_drift k R i hM row j) 2)
  have b : (∑ j,(drift k R i j)^2)≤(N:ℝ)*(driftCap N k M)^2 := by simpa using sq
  exact (single_diagonal_cap L _ A hA hu floor i).trans
    (add_le_add Lcap (div_le_div_of_nonneg_right b hu.le))

theorem determinant_site_product {N : ℕ} (L R A : Matrix (Fin N) (Fin N) ℝ)
    (k : ℝ) (hA : A.PosDef) (hS : (schur L (drift k R) A).PosDef)
    {u : ℝ} (hu : 0<u) (floor : ∀ z,u*sqMass z≤energy A z)
    (M : Fin N→ℝ) (pos : ∀ i,0≤M i) (drifts : ∀ i j,|R i j|≤M i)
    (rad : ∀ i,L i i≤(N:ℝ)*M i) :
    (schur L (drift k R) A).det ≤ ∏ i,siteCap N k (M i) u := by
  exact (hadamard_positive_det _ hS).trans <| prod_le_prod₀
    (fun i _ => (hS.diag_pos (i:=i)).le)
    (fun i _=>site_cap L R A k hA hu floor i (pos i) (drifts i) (rad i))

#print axioms hadamard_positive_det
#print axioms determinant_site_product
end AdS4CFT3.Twisted.RadialPinning
