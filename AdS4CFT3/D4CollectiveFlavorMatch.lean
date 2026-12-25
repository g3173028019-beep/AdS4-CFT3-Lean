import AdS4CFT3.D4CollectiveCurvatureAnalytic
import AdS4CFT3.D4CollectiveBoundarySymbols

/-! # Bulk bivectors versus boundary one-descendant symbols

This is an explicit linear map and inverse-on-image, not a comparison
of two dimension polynomials. A divergence-free boundary fermion
symbol a_i of flavor degree d is sent to the volume dual of x∧a:
this is transverse to the moving hyperplane by the duality criterion.
Its first divergence recovers (d+3)a, so it is injective. The
independently derived finite ranks then give surjectivity onto all
holomorphic, positive-κ one-Goldstino polarizations at flux N=d+1.
Dynamical shortening or monopole dressing is not assumed here. -/

noncomputable section
namespace AdS4CFT3.D4CollectiveFlavorMatch
open MvPolynomial
open D4CollectiveSymmetricCore (F P H)
open D4CollectiveBoundarySymbols (Symbols entry wedge)
open D4CollectiveCurvatureAnalytic (dual)
open D4GoldstinoKoszul (skew pull)
open D4CollectiveAnalytic (BivectorSections realizeSlots)
open DibaryonSections (NZ)

def matrix {d : ℕ} (a : Symbols d) (i j : F) : H (d+1) :=
  D4CollectiveMixedTensorCore.multiply i (a.1 j)

def polynomial {d : ℕ} (a : Symbols d) : Fin 6→H (d+1) :=
  dual (pull fun i j=>matrix a i j-matrix a j i)

theorem recovered {d : ℕ} (a : Symbols d) (i j : F) :
    (skew (dual (polynomial a)) i j).1=wedge (entry a) i j := by
  rw [polynomial,D4CollectiveCurvatureAnalytic.dual_involutive,
    D4GoldstinoKoszul.skew_diff]; rfl

theorem volume_injective {A : Type*} [AddCommGroup A] :
    Function.Injective (fun (b:Fin 6→A)=>skew (dual b)) := by
  intro a b e
  have t := congrArg pull e
  change pull (skew (dual a))=pull (skew (dual b)) at t
  rw [D4GoldstinoKoszul.pull_skew,D4GoldstinoKoszul.pull_skew] at t
  simpa only [D4CollectiveCurvatureAnalytic.dual_involutive] using congrArg dual t

theorem polynomial_add {d : ℕ} (a b : Symbols d) : polynomial (a+b)=polynomial a+polynomial b := by
  apply volume_injective; funext i j; apply Subtype.ext
  change (skew (dual (polynomial (a+b))) i j).1=(skew (dual (polynomial a+polynomial b)) i j).1
  rw [recovered,D4CollectiveCurvatureAnalytic.dual_add,D4GoldstinoKoszul.skew_add,
    Submodule.coe_add,recovered,recovered]
  change _*(_+_)-_*(_+_) = (_*_ - _*_)+(_*_ - _*_)
  unfold entry; ring

theorem polynomial_smul {d : ℕ} (c : ℂ) (a : Symbols d) : polynomial (c • a)=c • polynomial a := by
  apply volume_injective; funext i j; apply Subtype.ext
  change (skew (dual (polynomial (c • a))) i j).1=(skew (dual (c • polynomial a)) i j).1
  rw [recovered,D4CollectiveCurvatureAnalytic.dual_smul,D4GoldstinoKoszul.skew_smul,
    Submodule.coe_smul_of_tower,recovered]
  change _*(c • _)-_*(c • _)=c • (_*_ - _*_)
  rw [mul_smul_comm,mul_smul_comm,smul_sub]; rfl

theorem dual_eval {n : ℕ} (b : Fin 6→H n) (f : NZ) :
    dual (fun k=>eval f.1 (b k).1) = fun k=>eval f.1 ((dual b) k).1 := by
  funext i; fin_cases i <;> simp [dual]

theorem pointwise {d : ℕ} (a : Symbols d) (f : NZ) (i j : F) :
    skew (dual (fun k=>eval f.1 (polynomial a k).1)) i j=
      f.1 i*eval f.1 (entry a j)-f.1 j*eval f.1 (entry a i) := by
  rw [dual_eval,← D4CollectiveAnalytic.skew_point,recovered]
  simp [wedge,D4CollectiveDoubleKoszul.x]

theorem transverse {d : ℕ} (a : Symbols d) :
    realizeSlots 6 (d+1) (polynomial a) ∈ BivectorSections ((d+1:ℕ):ℤ) := by
  intro f
  apply (D4CollectiveCurvatureAnalytic.dual_criterion f.1 _).mpr
  intro i j k
  change D4CollectiveCurvatureAnalytic.wedgeAt f.1
    (skew (dual (fun s=>eval f.1 (polynomial a s).1))) i j k=0
  simp only [D4CollectiveCurvatureAnalytic.wedgeAt,pointwise]
  ring

def toBulk (d : ℕ) : Symbols d →ₗ[ℂ] BivectorSections ((d+1:ℕ):ℤ) where
  toFun a := ⟨realizeSlots 6 (d+1) (polynomial a),transverse a⟩
  map_add' a b := by
    apply Subtype.ext
    change realizeSlots 6 (d+1) (polynomial (a+b)) = realizeSlots 6 (d+1) (polynomial a)+realizeSlots 6 (d+1) (polynomial b)
    rw [polynomial_add,map_add]
  map_smul' c a := by
    apply Subtype.ext
    change realizeSlots 6 (d+1) (polynomial (c • a))=c • realizeSlots 6 (d+1) (polynomial a)
    rw [polynomial_smul,map_smul]

theorem injective (d : ℕ) : Function.Injective (toBulk d) := by
  intro a b h
  have e : realizeSlots 6 (d+1) (polynomial a)=realizeSlots 6 (d+1) (polynomial b) :=
    congrArg Subtype.val h
  have pol := (realizeSlots 6 (d+1)).injective e
  apply D4CollectiveBoundarySymbols.wedge_injective d
  funext i j
  change wedge (entry a) i j=wedge (entry b) i j
  rw [← recovered,← recovered,pol]

local instance hfinite (d : ℕ) : Module.Finite ℂ (H d) := Module.finite_of_finrank_pos (by
  rw [D4CollectiveSymmetricMultiplicity.polynomial_rank 3]; exact Nat.choose_pos (by omega))

theorem onto (d : ℕ) : Function.Surjective (toBulk d) := by
  letI : AddCommGroup (BivectorSections ((d+1:ℕ):ℤ)) := Module.addCommMonoidToAddCommGroup ℂ
  have eq : Module.finrank ℂ (Symbols d)=Module.finrank ℂ (BivectorSections ((d+1:ℕ):ℤ)) := by
    have a := D4CollectiveBoundarySymbols.rank d
    have b := D4CollectiveAnalytic.bivector_rank (d+1)
    ring_nf at a b; omega
  letI : Module.Finite ℂ (BivectorSections ((d+1:ℕ):ℤ)) := Module.finite_of_finrank_pos (by
    rw [← eq]; have e := D4CollectiveBoundarySymbols.rank d
    have pos : 0<(d+1)*(d+2)*(d+4) := by positivity
    omega)
  letI : AddCommGroup (Symbols d) := Module.addCommMonoidToAddCommGroup ℂ
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq (f:=toBulk d)).mp (injective d)

def boundaryBulk (d : ℕ) : Symbols d ≃ₗ[ℂ] BivectorSections ((d+1:ℕ):ℤ) :=
  LinearEquiv.ofBijective (toBulk d) ⟨injective d,onto d⟩

theorem every_section_is_generated (d : ℕ) (s : BivectorSections ((d+1:ℕ):ℤ)) :
    ∃ p : F→F→H (d+1), toBulk d (D4CollectiveBoundarySymbols.descendant d p)=s := by
  obtain ⟨a,ha⟩:=onto d s
  obtain ⟨p,hp⟩:=D4CollectiveBoundarySymbols.onto d a
  exact ⟨p,hp ▸ ha⟩

end AdS4CFT3.D4CollectiveFlavorMatch
#print axioms AdS4CFT3.D4CollectiveFlavorMatch.boundaryBulk
#print axioms AdS4CFT3.D4CollectiveFlavorMatch.every_section_is_generated
