import AdS4CFT3.D4CollectiveColorOperators

/-! # Ward-generated finite-color jets, not abstract operator labels

For arbitrary matrix fields, replace flavor k of the scalar by marked
flavor i and use the actual determinant first derivative. This multiplies
the i-th jet polynomial by the polarization source X_k. Extract precisely
those primary coefficients in which k occurs, antisymmetrize the two flavor
indices, and take linear combinations. The resulting independently
specified Ward operation has exactly the earlier single-Goldstino image.
Left/right color transformations act with the determinant character on
every individual jet and hence on this entire span. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveColorWard
open MvPolynomial Matrix
open D4CollectiveSymmetricCore (F P H)
open DibaryonDeterminant (Fields Weight matrixPol)
open D4CollectiveColorJet (cap)
open D4CollectiveColorOperators (factorial Experiment operator actualSector)
open D4CollectiveBoundarySymbols (Symbols descendant altern)

local instance finiteWeights (d : ℕ) : Fintype (Weight d) := D4CollectiveColorOperators.finiteWeights d

/-- Data p_ki represents a linear combination of chiral-primary
polarizations times supercharge parameters. Replacing p_ki with its
antisymmetrization is essential, since an unconstrained matrix of
derivatives would include the undesired flavor trace. -/
def ward (d : ℕ) (p : F→F→H (d+1)) (Y : Experiment d) : ℂ :=
  ∑ i, ∑ k, ∑ m : Weight d,
    factorial (m.1+Finsupp.single k 1)*(altern p k i).coeff (m.1+Finsupp.single k 1)*
      (X k*cap Y.1 (Y.2 i)).coeff (m.1+Finsupp.single k 1)

theorem absent_flavor (j : F) (m : F→₀ℕ) (q : P) (h : m j=0) :
    (X j*q).coeff m=0 := by
  rw [coeff_X_mul']
  simp [h]

theorem ward_equals (d : ℕ) (p : F→F→H (d+1)) :
    ward d p=operator d (descendant d p) := by
  funext Y
  change ward d p Y =
    ∑ i,∑ m : Weight d,factorial m.1*
      (D4CollectiveDoubleKoszul.divergence (fun k=>altern p k i)).coeff m.1*
      (cap Y.1 (Y.2 i)).coeff m.1
  unfold ward
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro m _
  simp only [D4CollectiveDoubleKoszul.divergence,coeff_sum,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro k _
  exact (D4CollectiveColorOperators.coefficient_replacement m k (altern p k i) (cap Y.1 (Y.2 i))).symm

theorem ward_image (d : ℕ) :
    Set.range (ward d)=Set.range (operator d) := by
  ext o; constructor
  · rintro ⟨p,rfl⟩
    exact ⟨descendant d p,(ward_equals d p).symm⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨p,h⟩:=D4CollectiveBoundarySymbols.onto d a
    exact ⟨p,(ward_equals d p).trans (congrArg (operator d) h)⟩

theorem generated_sector (d : ℕ) :
    Submodule.span ℂ (Set.range (ward d))=actualSector d := by
  rw [ward_image]
  exact Submodule.span_eq_of_le (LinearMap.range (operator d)) (by rintro _ ⟨a,rfl⟩;exact ⟨a,rfl⟩)
    (by rintro _ ⟨a,rfl⟩;exact Submodule.subset_span ⟨a,rfl⟩)

def gauge {n : ℕ} (l r : Matrix (Fin n) (Fin n) ℂ) (A : Fields n) : Fields n :=
  fun i=>l*A i*r

theorem sum_pencil {n : ℕ} (A : Fields n) :
    matrixPol A=∑ i : F, (X (R:=ℂ) i:P) • (C (σ:=F) (R:=ℂ)).mapMatrix (A i) := by
  ext a b
  simp [DibaryonDeterminant.matrixPol,Matrix.sum_apply,smul_eq_mul,mul_comm]

theorem gauge_pencil {n : ℕ} (l r : Matrix (Fin n) (Fin n) ℂ) (A : Fields n) :
    matrixPol (gauge l r A)=C.mapMatrix l*matrixPol A*C.mapMatrix r := by
  rw [sum_pencil,sum_pencil,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp [gauge,Matrix.mul_smul,Matrix.smul_mul,map_mul]

theorem jet_gauge {n : ℕ} (l r W : Matrix (Fin n) (Fin n) ℂ) (A : Fields n) :
    cap (gauge l r A) (l*W*r)=C (l.det*r.det)*cap A W := by
  rw [cap,gauge_pencil,map_mul,map_mul,D4CollectiveColorJet.cap_covariance]
  simp only [RingHom.map_det,cap,map_mul]

theorem physical_covariance {d : ℕ} (l r : Matrix (Fin (d+1)) (Fin (d+1)) ℂ)
    (a : Symbols d) (Y : Experiment d) :
    operator d a (gauge l r Y.1,gauge l r Y.2)=
      (l.det*r.det)*operator d a Y := by
  change (∑ i, ∑ e : Weight d, factorial e.1*(a.1 i).1.coeff e.1*
    (cap (gauge l r Y.1) (l*Y.2 i*r)).coeff e.1) =
    (l.det*r.det)*∑ i,∑ e : Weight d,factorial e.1*(a.1 i).1.coeff e.1*(cap Y.1 (Y.2 i)).coeff e.1
  simp only [jet_gauge,coeff_C_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro e _; ring

theorem neutral_under_special {d : ℕ} (l r : Matrix (Fin (d+1)) (Fin (d+1)) ℂ)
    (hl:l.det=1) (hr:r.det=1) (a : Symbols d) (Y : Experiment d) :
    operator d a (gauge l r Y.1,gauge l r Y.2)=operator d a Y := by
  rw [physical_covariance,hl,hr,one_mul,one_mul]

/-- The complex finite-color dimension follows *after* independent
actual Ward generators and color covariance have been checked. -/
theorem ward_rank (d : ℕ) :
    2*Module.finrank ℂ (Submodule.span ℂ (Set.range (ward d)))=(d+1)*(d+2)*(d+4) := by
  rw [generated_sector,D4CollectiveColorOperators.exact_rank]

end AdS4CFT3.D4CollectiveColorWard
#print axioms AdS4CFT3.D4CollectiveColorWard.ward_rank
#print axioms AdS4CFT3.D4CollectiveColorWard.physical_covariance
