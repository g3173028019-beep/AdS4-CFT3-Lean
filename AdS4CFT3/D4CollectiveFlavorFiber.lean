import AdS4CFT3.D4CollectiveFlavorMatch
import AdS4CFT3.D4CollectiveFlavorAction
import AdS4CFT3.D4CollectiveFlavorVolume

/-! # SU(4) pointwise covariance of the bulk first-descendant dictionary

This relates two separately specified actions: the divergence-free
boundary vector field changes by flavor push-forward, while each
holomorphic brane bivector belongs to the kernel of the transformed
normal and changes by the inverse transpose on each tangent index.
The determinant twist from the ambient flavor volume is indispensable
away from SL(4). The statement holds on the entire punctured space,
and extends to every global first-Goldstino section by the bijection. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveFlavorFiber
open MvPolynomial Matrix
open D4CollectiveSymmetricCore (F P H)
open D4CollectiveDoubleKoszul (x)
open D4CollectiveBoundarySymbols (Symbols entry)
open D4CollectiveFlavorAction (M field act sub mix linear)
open D4CollectiveFlavorVolume (dualWedge)
open D4CollectiveFlavorMatch (boundaryBulk polynomial)
open D4CollectiveAnalytic (BivectorSections)
open DibaryonSections (C4 NZ)

theorem eval_mix (g : M) (a : F→P) (z : C4) (i : F) :
    eval z (mix g a i)=(g*ᵥ(fun j=>eval z (a j))) i := by
  simp [D4CollectiveFlavorAction.mix_eq,Matrix.mulVec,dotProduct]

theorem eval_sub (g : M) (p : P) (z : C4) :
    eval z (sub g p)=eval (g*ᵥz) p := by
  change aeval z (aeval (linear g) p)=aeval (g*ᵥz) p
  rw [comp_aeval_apply]
  have pt : (fun i=>(aeval z) (linear g i))=g*ᵥz := by
    funext i; change eval z (mix g x i)=_
    simpa [x] using eval_mix g x z i
  rw [pt]

def value {d : ℕ} (a : Symbols d) (z : C4) : C4 := fun i=>eval z (entry a i)

theorem value_transform {d : ℕ} {g h : M} (e : h*g=1) (a : Symbols d) (z : C4) :
    value (act g h e a) z=g*ᵥ(value a (h*ᵥz)) := by
  funext i; change eval z (mix g (fun j=>sub h (entry a j)) i)=_
  rw [eval_mix]
  simp only [eval_sub]; rfl

/-- The honest six-slot holomorphic section evaluated on its punctured
fiber; no choice of a chart, complement or right inverse. -/
def atFrame {k : ℤ} (s : BivectorSections k) (z : NZ) : M :=
  Matrix.of (D4GoldstinoKoszul.skew (fun i=>(s.1 i).1 z))

theorem atFrame_faithful {k : ℤ} {s t : BivectorSections k}
    (e : ∀ z,atFrame s z=atFrame t z) : s=t := by
  apply Subtype.ext; funext i; apply Subtype.ext; funext z
  have eq := congrArg D4GoldstinoKoszul.pull (e z)
  change D4GoldstinoKoszul.pull (D4GoldstinoKoszul.skew (fun k=>(s.1 k).1 z)) =
    D4GoldstinoKoszul.pull (D4GoldstinoKoszul.skew (fun k=>(t.1 k).1 z)) at eq
  simpa only [D4GoldstinoKoszul.pull_skew] using congrFun eq i

theorem formula {d : ℕ} (a : Symbols d) (z : NZ) :
    atFrame (boundaryBulk d a) z=dualWedge z.1 (value a z.1) := by
  apply Matrix.ext; intro i j
  change D4GoldstinoKoszul.skew (fun k=>eval z.1 (polynomial a k).1) i j=_
  fin_cases i <;> fin_cases j <;>
    simp [polynomial,D4CollectiveCurvatureAnalytic.dual,D4GoldstinoKoszul.pull,
      D4GoldstinoKoszul.skew,D4CollectiveFlavorMatch.matrix,D4CollectiveMixedTensorCore.multiply,
      D4CollectiveFlavorVolume.dualWedge,D4CollectiveFlavorVolume.minor,x,value,entry]

def moved (g h : M) (rightInv : g*h=1) (z : NZ) : NZ :=
  ⟨h*ᵥz.1,by
    intro zero
    have id : g*ᵥ(h*ᵥz.1)=z.1 := by rw [Matrix.mulVec_mulVec,rightInv,Matrix.one_mulVec]
    rw [zero,Matrix.mulVec_zero] at id
    exact z.2 id.symm⟩

theorem covariance {d : ℕ} {g h : M} (l : h*g=1) (r : g*h=1) (a : Symbols d) (z : NZ) :
    atFrame (boundaryBulk d (act g h l a)) z=
      g.det • (h.transpose*atFrame (boundaryBulk d a) (moved g h r z)*h) := by
  rw [formula,formula,value_transform l]
  have inv : g*ᵥ(h*ᵥz.1)=z.1 := by rw [Matrix.mulVec_mulVec,r,Matrix.one_mulVec]
  change dualWedge z.1 _ = g.det • (h.transpose*dualWedge (h*ᵥz.1) (value a (h*ᵥz.1))*h)
  simpa only [inv] using D4CollectiveFlavorVolume.natural r (h*ᵥz.1) (value a (h*ᵥz.1))

theorem special_covariance {d : ℕ} {g h : M} (l : h*g=1) (r : g*h=1) (unit:g.det=1)
    (a : Symbols d) (z : NZ) :
    atFrame (boundaryBulk d (act g h l a)) z=
      h.transpose*atFrame (boundaryBulk d a) (moved g h r z)*h := by
  rw [covariance l r,unit,one_smul]

/-- Transported action used only to state an existence/uniqueness
result about the independently specified physical change of frame. -/
def rotate {d : ℕ} (g h : M) (e : h*g=1) (s : BivectorSections ((d+1:ℕ):ℤ)) :
    BivectorSections ((d+1:ℕ):ℤ) :=
  boundaryBulk d (act g h e ((boundaryBulk d).symm s))

theorem unique_rotation {d : ℕ} {g h : M} (l : h*g=1) (r : g*h=1)
    (s : BivectorSections ((d+1:ℕ):ℤ)) :
    ∃! t : BivectorSections ((d+1:ℕ):ℤ),∀ z,atFrame t z=
      g.det • (h.transpose*atFrame s (moved g h r z)*h) := by
  have eq (z : NZ) : atFrame (rotate g h l s) z=
      g.det • (h.transpose*atFrame s (moved g h r z)*h) := by
    rw [rotate,covariance l r,LinearEquiv.apply_symm_apply]
  exact ⟨rotate g h l s,eq,fun t H=>atFrame_faithful fun z=>(H z).trans (eq z).symm⟩

end AdS4CFT3.D4CollectiveFlavorFiber
#print axioms AdS4CFT3.D4CollectiveFlavorFiber.special_covariance
#print axioms AdS4CFT3.D4CollectiveFlavorFiber.unique_rotation
