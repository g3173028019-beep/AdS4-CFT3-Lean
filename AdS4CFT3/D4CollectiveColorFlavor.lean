import AdS4CFT3.D4CollectiveColorWard
import AdS4CFT3.D4CollectiveFlavorFiber
import AdS4CFT3.D4CollectiveApolar

/-! # Finite-color SU(4) intertwining on genuine one-insertion observables

The scalar pencil and the marked flavor transform in opposite flavor
representations. The determinant jet is linear only in its marked
color matrix; no linearity in a scalar background is assumed. Apolar
transpose-adjointness then makes evaluation on the transformed
matrix fields exactly equal to the transformed boundary symbol. This
intertwines with the *physical* inverse-transpose action on the bulk
fibers from the volume theorem, without testing only diagonal colors. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveColorFlavor
open Matrix MvPolynomial
open D4CollectiveSymmetricCore (F P H)
open D4CollectiveBoundarySymbols (Symbols entry)
open D4CollectiveFlavorAction (M sub act mix)
open D4CollectiveApolar (pair)
open D4CollectiveColorJet (cap jet)
open DibaryonDeterminant (Fields matrixPol Weight)
open D4CollectiveColorOperators (Experiment operator bulkOperator)
open D4CollectiveAnalytic (BivectorSections)

local instance finite (d : ℕ) : Fintype (Weight d) := D4CollectiveColorOperators.finiteWeights d

def flavor {n : ℕ} (g : M) (A : Fields n) : Fields n :=
  fun i=>∑ j,g i j • A j

/-- Transpose arises from the dual polarization argument of the
scalar background determinant; g acts on labeled scalar matrices. -/
theorem pencil {n : ℕ} (g : M) (A : Fields n) :
    matrixPol (flavor g A)=(sub g.transpose).toRingHom.mapMatrix (matrixPol A) := by
  apply Matrix.ext; intro a b
  change (∑ i,C ((∑ j,g i j • A j) a b)*X i) =
    sub g.transpose (∑ j,C (A j a b)*X j)
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,map_sum,map_mul,
    D4CollectiveFlavorAction.sub_C,D4CollectiveFlavorAction.sub,aeval_X,D4CollectiveFlavorAction.linear,
    D4CollectiveFlavorAction.mix_eq,D4CollectiveDoubleKoszul.x,Matrix.transpose_apply,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  simp [map_mul]; ring

theorem fixed_marker {n : ℕ} (g : M) (W : Matrix (Fin n) (Fin n) ℂ) :
    (sub g).toRingHom.mapMatrix (C.mapMatrix W)=C.mapMatrix W := by
  apply Matrix.ext; intro a b; exact D4CollectiveFlavorAction.sub_C _ _

theorem jet_pull {n : ℕ} (g : M) (A : Fields n) (W : Matrix (Fin n) (Fin n) ℂ) :
    cap (flavor g A) W=sub g.transpose (cap A W) := by
  change jet (matrixPol (flavor g A)) (C.mapMatrix W)=
    (sub g.transpose).toRingHom (jet (matrixPol A) (C.mapMatrix W))
  rw [pencil,D4CollectiveColorJet.apply_jet,fixed_marker]

theorem jet_summed {n : ℕ} (g : M) (A B : Fields n) (k : F) :
    cap A (flavor g B k)=∑ i,C (g k i)*cap A (B i) := by
  have E : (C (σ:=F) (R:=ℂ)).mapMatrix (flavor g B k)=
      ∑ i,(C (g k i):P) • C.mapMatrix (B i) := by
    apply Matrix.ext; intro a b
    change C ((∑ i,g k i • B i) a b)=_
    simp [Matrix.sum_apply,smul_eq_mul]
  rw [cap,jet,E,Matrix.mul_sum,Matrix.trace_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Matrix.mul_smul,Matrix.trace_smul]; rfl

theorem observation (d : ℕ) (a : Symbols d) (Y : Experiment d) :
    operator d a Y=∑ i,pair (entry a i) (cap Y.1 (Y.2 i)) := by
  change (∑ i,∑ m : Weight d, D4CollectiveColorOperators.factorial m.1*(entry a i).coeff m.1*
    (cap Y.1 (Y.2 i)).coeff m.1)=_
  apply Finset.sum_congr rfl; intro i _
  exact (D4CollectiveApolar.fixed_degree (a.1 i) _).symm

def transform {d : ℕ} (g h : M) (Y : Experiment d) : Experiment d :=
  (flavor h Y.1,flavor g.transpose Y.2)

theorem operator_covariance {d : ℕ} {g h : M} (e : h*g=1) (a : Symbols d) (Y : Experiment d) :
    operator d (act g h e a) Y=operator d a (transform g h Y) := by
  rw [observation,observation]
  calc
    (∑ i,pair (entry (act g h e a) i) (cap Y.1 (Y.2 i))) =
      ∑ i,∑ k,g i k*pair (entry a k) (sub h.transpose (cap Y.1 (Y.2 i))) := by
        apply Finset.sum_congr rfl; intro i _
        rw [D4CollectiveFlavorAction.act_entry,D4CollectiveFlavorAction.field,
          D4CollectiveFlavorAction.mix_eq,D4CollectiveApolar.sum_left]
        apply Finset.sum_congr rfl; intro k _
        rw [D4CollectiveApolar.scalar_left,D4CollectiveApolar.transpose_adjoint]
    _ = ∑ k,pair (entry a k) (cap (transform g h Y).1 ((transform g h Y).2 k)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro k _
        change _=pair (entry a k) (cap (flavor h Y.1) (flavor g.transpose Y.2 k))
        rw [jet_summed,D4CollectiveApolar.sum_right]
        apply Finset.sum_congr rfl; intro i _
        rw [D4CollectiveApolar.scalar_right,jet_pull]; rfl

theorem dictionary {d : ℕ} {g h : M} (l : h*g=1)
    (s : BivectorSections ((d+1:ℕ):ℤ)) (Y : Experiment d) :
    (bulkOperator d (D4CollectiveFlavorFiber.rotate g h l s)).1 Y=
      (bulkOperator d s).1 (transform g h Y) := by
  change operator d ((D4CollectiveFlavorMatch.boundaryBulk d).symm
    (D4CollectiveFlavorMatch.boundaryBulk d _)) Y=
    operator d ((D4CollectiveFlavorMatch.boundaryBulk d).symm s) (transform g h Y)
  rw [LinearEquiv.symm_apply_apply]
  exact operator_covariance l _ _

/-- Independent observable and fiber transformation laws in one
square. The codomain is the genuine tested color functional space,
not a copy of the flavor-polynomial module with a defined action. -/
theorem commuting_square {d : ℕ} {g h : M} (l : h*g=1) (r : g*h=1) (u : g.det=1)
    (s : BivectorSections ((d+1:ℕ):ℤ)) :
    ∃! t : BivectorSections ((d+1:ℕ):ℤ),
      (∀ z,D4CollectiveFlavorFiber.atFrame t z=h.transpose*
        D4CollectiveFlavorFiber.atFrame s (D4CollectiveFlavorFiber.moved g h r z)*h) ∧
      (∀ Y,(bulkOperator d t).1 Y=(bulkOperator d s).1 (transform g h Y)) := by
  let t:=D4CollectiveFlavorFiber.rotate g h l s
  have fiber (z) : D4CollectiveFlavorFiber.atFrame t z=h.transpose*
      D4CollectiveFlavorFiber.atFrame s (D4CollectiveFlavorFiber.moved g h r z)*h := by
    simp only [t,D4CollectiveFlavorFiber.rotate,D4CollectiveFlavorFiber.special_covariance l r u,
      LinearEquiv.apply_symm_apply]
  refine ⟨t,⟨fiber,dictionary l s⟩,?_⟩
  intro x hx; exact D4CollectiveFlavorFiber.atFrame_faithful fun z=>(hx.1 z).trans (fiber z).symm

end AdS4CFT3.D4CollectiveColorFlavor
#print axioms AdS4CFT3.D4CollectiveColorFlavor.operator_covariance
#print axioms AdS4CFT3.D4CollectiveColorFlavor.commuting_square
