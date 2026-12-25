import AdS4CFT3.LensOrbitalIso
import AdS4CFT3.AdSOrbitalEquiv
/-! The bracket-generated classical bulk Killing superalgebra on the
global AdS₄ times the positive standard lens: both even factors are
actual orbital Killing vector fields, the odd part consists of the
actual global Killing-spinor PDE solutions. The three geometric
brackets intertwine the real osp(N|4) supermatrix brackets. -/
noncomputable section
namespace AdS4CFT3.BulkKillingAlgebra
open Geometry HopfClifford SphereSpinConnection GravitinoClifford AdSSymplectic
open Orthosymplectic KillingSuperalgebra AdSKillingCurrent InternalKillingBracket
open LensRRank SpinCommutator Matrix

abbrev Even (k : ℕ) := core k 0 × AdSOrbitalEquiv.lorentz
abbrev OddSpace (L : ℝ) (k : ℕ) := GlobalKillingSpinors.solutions L k 0

variable {k : ℕ} [NeZero k]
def components : Even k ≃ₗ[ℝ] (LensOrbitalIso.skewMatrix (Label k 0)×AdSOrbitalLie.symplectic) :=
  LinearEquiv.prodCongr (LensOrbitalIso.equiv k) AdSOrbitalEquiv.equiv.symm

def matrix (F : Even k) : Full (Label k 0) := embedEven (components F).1.val (components F).2.val

theorem even_injective : Function.Injective (matrix (k:=k)) := by
  intro E F h;apply components.injective;apply Prod.ext <;> apply Subtype.ext
  · exact congrArg (fun A:Full (Label k 0)=>A.toBlocks₁₁) h
  · exact congrArg (fun A:Full (Label k 0)=>A.toBlocks₂₂) h

theorem even_onto (B : Full (Label k 0)) : homogeneous false B ↔ ∃ F : Even k,B=matrix F := by
  constructor
  · rintro ⟨A,D,hA,hD,rfl⟩
    refine ⟨components.symm (⟨A,hA⟩,⟨D,hD⟩),?_⟩;simp only [matrix,LinearEquiv.apply_symm_apply]
  · rintro ⟨F,rfl⟩;exact ⟨_,_,(components F).1.property,(components F).2.property,rfl⟩

/-- Active orbital vector brackets, with the sign relative to the
geometric pullback bracket checked by differentiation in the two factors. -/
def evenEven (E F : Even k) : Even k :=
  (⟨br E.1.val F.1.val,LensOrbitalIso.closed k E.1 F.1⟩,
   ⟨br E.2.val F.2.val,AdSOrbitalEquiv.bracket_closed E.2 F.2⟩)

theorem even_even (E F : Even k) :
    matrix (evenEven E F)=superBracket false false (matrix E) (matrix F) := by
  rw [matrix,matrix,matrix,Orthosymplectic.even_even]
  congr 1
  · exact LensOrbitalIso.intertwines k E.1 F.1
  · exact AdSOrbitalEquiv.intertwines E.2 F.2

/-- Both components are the genuine 11d Majorana vector current,
proved with its single physical normalization in ElevenCurrent. -/
def currents (Q P : Odd (Label k 0)) : Even k :=
  (⟨physical Q P,Submodule.subset_span ⟨(Q,P),rfl⟩⟩,⟨generator (ad Q P),infinitesimal_isometry _⟩)

def oddOdd (L : ℝ) (ψ φ : OddSpace L k) : Even k :=
  currents (oddCoordinates L k 0 ψ) (oddCoordinates L k 0 φ)

set_option maxHeartbeats 1500000 in
theorem currents_matrix (Q P : Odd (Label k 0)) : matrix (currents Q P)=embedEven (ri Q P) (ad Q P) := by
  have hi : (components (currents Q P)).1.val=ri Q P := spinM_field Q P
  let extField:AdSOrbitalEquiv.lorentz := ⟨generator (ad Q P),infinitesimal_isometry _⟩
  have he : (AdSOrbitalEquiv.equiv.symm extField).val=ad Q P :=
    (AdSOrbitalEquiv.inverse_eq extField).trans (AdSOrbitalLie.spin_inverse (ad Q P) (ad_symplectic Q P))
  exact congrArg₂ (embedEven (ι:=Label k 0)) hi he

theorem odd_odd (L : ℝ) (ψ φ : OddSpace L k) :
    matrix (oddOdd L ψ φ)=superBracket true true (supercharge L k 0 ψ) (supercharge L k 0 φ) := by
  rw [bracket_of_fields,oddOdd,currents_matrix]

/-- Restrict the analytic active internal spinorial derivative to the
real invariant fiber, now for any bracket-generated even field, not
just a single odd-odd bracket. -/
def lensAction (R : ℝ) (hR : R≠0) (m : Vec) (A : core k 0) (w : RealSpin k 0) : RealSpin k 0 :=
  ⟨LensKosmann.active R m A.val w.val 0,by
    rw [LensKosmann.active_formula R hR m _ (LensRSymmetry.core_le_so k 0 A.property),sub_zero,
      LensOrbitalIso.action _ A.property];exact ((coords k 0).symm _).property⟩

theorem lens_coords (R : ℝ) (hR : R≠0) (m : Vec) (A : core k 0) (w : RealSpin k 0) :
    coords k 0 (lensAction R hR m A w)=(LensOrbitalIso.equiv k A).val *ᵥ coords k 0 w := by
  have he : lensAction R hR m A w=(coords k 0).symm ((LensOrbitalIso.equiv k A).val *ᵥ coords k 0 w) := by
    apply Subtype.ext
    change LensKosmann.active R m A.val w.val 0=_
    rw [LensKosmann.active_formula R hR m _ (LensRSymmetry.core_le_so k 0 A.property),sub_zero];exact LensOrbitalIso.action _ A.property _
  rw [he,LinearEquiv.apply_symm_apply]

def totalAction (L : ℝ) (hL : 0<L) (n : Ambient) (m : Vec) (E : Even k) (T : Odd (Label k 0)) : Odd (Label k 0) :=
  fun i a=>AdSKosmann.active L n (AdSOrbitalLie.spin E.2.val) (column T a) 0 i+
    coords k 0 (lensAction (2*L) (by positivity) m E.1 (rowSpin T i)) a

theorem action_matrix (L : ℝ) (hL : 0<L) (n : Ambient) (m : Vec) (E : Even k) (T : Odd (Label k 0)) :
    totalAction L hL n m E T=(components E).2.val*T-T*(components E).1.val := by
  ext i a
  let A:=(components E).1.val
  let D:=(components E).2.val
  have hd : D=AdSOrbitalLie.spin E.2.val := AdSOrbitalEquiv.inverse_eq _
  have ha : A.transpose= -A := (components E).1.property
  have hr (b : Label k 0): A a b= -A b a:=congrFun (congrFun ha b) a
  change _=(D*T-T*A) i a
  simp only [totalAction,AdSKosmann.active_formula L hL.ne',sub_zero,lens_coords,rowSpin,LinearEquiv.apply_symm_apply]
  change (AdSOrbitalLie.spin E.2.val *ᵥ column T a) i+(A *ᵥ T i) a=_
  rw [←hd];simp only [Matrix.sub_apply,Matrix.mul_apply,Matrix.mulVec,dotProduct,column,hr,
    neg_mul,mul_comm (A _ _) (T i _),Finset.sum_neg_distrib,sub_eq_add_neg]

def evenOdd (L : ℝ) (hL : 0<L) (n : Ambient) (m : Vec) (E : Even k) (ψ : OddSpace L k) : OddSpace L k :=
  (oddCoordinates L k 0).symm (totalAction L hL n m E (oddCoordinates L k 0 ψ))

theorem even_odd (L : ℝ) (hL : 0<L) (n : Ambient) (m : Vec) (E : Even k) (ψ : OddSpace L k) :
    supercharge L k 0 (evenOdd L hL n m E ψ)=superBracket false true (matrix E) (supercharge L k 0 ψ) := by
  rw [matrix,supercharge,supercharge,Orthosymplectic.even_odd _ _ _ (components E).1.property (components E).2.property,
    evenOdd,LinearEquiv.apply_symm_apply,action_matrix]

/-- Simultaneous graded identification: bijective to the two homogeneous
parts, preserving all independent geometric brackets. Matrix super-Jacobi
therefore applies to the actual classical fields, including non-factorized
odd parameters. This is not a boundary Hilbert-space equivalence. -/
theorem standard_bulk_superalgebra (L : ℝ) (hL : 0<L) (n : Ambient) (m : Vec) :
  (Function.Injective (matrix (k:=k)) ∧ ∀ B,homogeneous false B ↔ ∃ E:Even k,B=matrix E) ∧
  (Function.Injective (supercharge L k 0) ∧ ∀ B,homogeneous true B ↔ ∃ ψ,B=supercharge L k 0 ψ) ∧
  (∀ E F:Even k,matrix (evenEven E F)=superBracket false false (matrix E) (matrix F)) ∧
  (∀ E:Even k,∀ ψ:OddSpace L k,supercharge L k 0 (evenOdd L hL n m E ψ)=superBracket false true (matrix E) (supercharge L k 0 ψ)) ∧
  (∀ ψ φ:OddSpace L k,matrix (oddOdd L ψ φ)=superBracket true true (supercharge L k 0 ψ) (supercharge L k 0 φ)) :=
  ⟨⟨even_injective,even_onto⟩,⟨supercharge_injective L k 0,all_odd_blocks L k 0⟩,even_even,even_odd L hL n m,odd_odd L⟩
end AdS4CFT3.BulkKillingAlgebra
#print axioms AdS4CFT3.BulkKillingAlgebra.standard_bulk_superalgebra
