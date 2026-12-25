import AdS4CFT3.TwistedRadialPathVolume
/-!
# A spanning-path determinant bound and a telescoping separation cost

The radial Schur determinant pays for each retained edge once. When
the interaction has an exponential floor in the physical separation,
the product telescopes to the *total diameter*, not rank times the
largest gap. Thus the lower determinant bound does not require any
microscopic spacing law, or even an upper bound on a single gap. One
angular bulk site contributes the only angular denominator.
-/
noncomputable section
namespace AdS4CFT3.Twisted.RadialPinning
open Matrix Finset CollectiveCompliance
open scoped Matrix

def wallWeights {n : ℕ} (D : ℝ) (y : Fin n→ℝ) : Fin (n+1)→ℝ :=
  Fin.cases ((Real.sqrt D)⁻¹) (fun r => Real.sqrt (y r/2))

def wallFrame {n : ℕ} (D : ℝ) (y : Fin n→ℝ) (u : Fin (n+1)→ℝ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ := diagonal (wallWeights D y)*pathFrame u

theorem weightedFrame_square {n : ℕ} {D : ℝ} (hD : 0<D) (y : Fin n→ℝ)
    (hy : ∀ i,0<y i) (u : Fin (n+1)→ℝ) :
    (wallFrame D y u).det^2 =
      (∑ j,u j)^2/D*(∏ r,y r/2) := by
  rw [wallFrame,det_mul,det_diagonal,pathFrame_det,mul_pow,←Finset.prod_pow,Fin.prod_univ_succ]
  have h (i : Fin n) := Real.sq_sqrt (div_nonneg (hy i).le (by norm_num : (0:ℝ)≤2))
  simp only [wallWeights,Fin.cases_zero,Fin.cases_succ,inv_pow,Real.sq_sqrt hD.le,h]
  ring

theorem weightedFrame_energy {n : ℕ} {D : ℝ} (hD : 0<D) (y : Fin n→ℝ)
    (hy : ∀ i,0<y i) (u x : Fin (n+1)→ℝ) :
    sqMass (wallFrame D y u *ᵥ x) =
      (∑ j,u j*x j)^2/D + ∑ r : Fin n,(y r/2)*(x r.succ-x r.castSucc)^2 := by
  rw [sqMass,Fin.sum_univ_succ]
  simp only [wallFrame,←Matrix.mulVec_mulVec,Matrix.mulVec_diagonal,wallWeights,
    Fin.cases_zero,Fin.cases_succ,pathFrame_zero,pathFrame_succ,mul_pow,inv_pow,Real.sq_sqrt hD.le]
  have h (i : Fin n) := Real.sq_sqrt (div_nonneg (hy i).le (by norm_num : (0:ℝ)≤2))
  simp only [h]
  ring

theorem neighbor_actual_energy {n : ℕ} (Y : Fin (n+1)→Fin (n+1)→ℝ)
    (Y0 : ∀ i j,0≤Y i j) (x : Fin (n+1)→ℝ) :
    (∑ r : Fin n,Y r.castSucc r.succ/2*(x r.succ-x r.castSucc)^2) ≤ graphEnergy Y x := by
  let e (i j : Fin (n+1)) := Y i j*(x i-x j)^2
  have pos (i j : Fin (n+1)) : 0≤e i j := mul_nonneg (Y0 i j) (sq_nonneg _)
  have take : (∑ r : Fin n,e r.castSucc r.succ) ≤ ∑ i,∑ j,e i j := by
    calc
      _ ≤ ∑ r : Fin n,∑ j,e r.castSucc j :=
        sum_le_sum (fun r _ => single_le_sum (fun j _ => pos _ j) (mem_univ r.succ))
      _ ≤ _ := by rw [Fin.sum_univ_castSucc];exact le_add_of_nonneg_right (sum_nonneg fun j _ => pos _ j)
  calc
    _ = (1/2:ℝ)*(∑ r : Fin n,e r.castSucc r.succ) := by
      rw [mul_sum];apply sum_congr rfl;intro i _;dsimp [e];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left take (by norm_num)

/-- Lower bound on the full positive radial determinant, not just the
collective Rayleigh quotient. -/
theorem radial_spanning_path {n : ℕ} (L B A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hA : A.PosDef) (Ssym : (schur L B A).IsHermitian)
    (Y : Fin (n+1)→Fin (n+1)→ℝ) (Y0 : ∀ i j,0≤Y i j)
    (graph : ∀ x,energy L x=graphEnergy Y x) (b : Fin (n+1)) {k : ℝ} (hk : k≠0)
    (charge : ∑ j,B j b=k) (chain : ∀ r : Fin n,0<Y r.castSucc r.succ) :
    k^2/(A b b)*(∏ r : Fin n, Y r.castSucc r.succ/2) ≤ (schur L B A).det := by
  let y := fun r : Fin n => Y r.castSucc r.succ
  let u := fun i : Fin (n+1) => B i b
  let H := wallFrame (A b b) y u
  have D : 0<A b b := hA.diag_pos
  have sumu : (∑ i,u i)=k := charge
  have sq := weightedFrame_square D y chain u
  rw [sumu] at sq
  have corr : H.det≠0 := by
    intro z
    change H.det^2=_ at sq
    have p : 0<k^2/(A b b)*(∏ r,y r/2) :=
      mul_pos (div_pos (sq_pos_of_ne_zero hk) D) (prod_pos (fun r _ => div_pos (chain r) (by norm_num)))
    rw [z,zero_pow (by decide),eq_comm] at sq
    exact p.ne' sq
  rw [←sq]
  apply det_gram_lower _ _ Ssym corr
  intro x
  rw [weightedFrame_energy D y chain u x, schur_energy,graph x,add_comm (graphEnergy Y x)]
  apply add_le_add _ (neighbor_actual_energy Y Y0 x)
  apply (div_le_iff₀ D).mpr
  simpa [u,Matrix.mulVec,dotProduct,mul_comm] using single_site_lower hA (B.transpose *ᵥ x) b

theorem sum_path_steps {n : ℕ} (r : Fin (n+1)→ℝ) :
    (∑ i : Fin n,(r i.succ-r i.castSucc))=r (Fin.last n)-r 0 := by
  have e := (Fin.sum_univ_succ r).symm.trans (Fin.sum_univ_castSucc r)
  rw [Finset.sum_sub_distrib]
  linarith only [e]

theorem span_product {n : ℕ} (r : Fin (n+1)→ℝ) (y : Fin n→ℝ) {c : ℝ} (hc : 0<c)
    (floor : ∀ i,c*Real.exp (-(r i.succ-r i.castSucc)) ≤ y i) :
    c^n*Real.exp (-(r (Fin.last n)-r 0)) ≤ ∏ i,y i := by
  have e := Finset.prod_le_prod₀ (s:=univ) (fun i _ => (mul_pos hc (Real.exp_pos _)).le)
    (fun i _ => floor i)
  rw [Finset.prod_mul_distrib,←Real.exp_sum,Finset.sum_neg_distrib,sum_path_steps] at e
  simpa using e

theorem radial_diameter_lower {n : ℕ} (L B A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hA : A.PosDef) (Ssym : (schur L B A).IsHermitian)
    (Y : Fin (n+1)→Fin (n+1)→ℝ) (Y0 : ∀ i j,0≤Y i j)
    (graph : ∀ x,energy L x=graphEnergy Y x) (b : Fin (n+1)) {k : ℝ} (hk : k≠0)
    (charge : ∑ j,B j b=k) (r : Fin (n+1)→ℝ) {c : ℝ} (hc : 0<c)
    (floor : ∀ i : Fin n,c*Real.exp (-(r i.succ-r i.castSucc)) ≤ Y i.castSucc i.succ) :
    k^2/(A b b)*(c/2)^n*Real.exp (-(r (Fin.last n)-r 0)) ≤ (schur L B A).det := by
  have D : 0<A b b := hA.diag_pos
  have F (i : Fin n) : c/2*Real.exp (-(r i.succ-r i.castSucc))≤Y i.castSucc i.succ/2 := by
    linarith only [floor i]
  have prod := span_product r _ (div_pos hc (by norm_num : (0:ℝ)<2)) F
  have take := radial_spanning_path L B A hA Ssym Y Y0 graph b hk charge
    (fun i => (mul_pos hc (Real.exp_pos _)).trans_le (floor i))
  exact (by rw [mul_assoc];exact (mul_le_mul_of_nonneg_left prod (div_nonneg (sq_nonneg k) D.le)).trans take)

#print axioms radial_spanning_path
#print axioms radial_diameter_lower
end AdS4CFT3.Twisted.RadialPinning
