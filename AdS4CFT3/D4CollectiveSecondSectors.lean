import AdS4CFT3.D4CollectiveSecondColorWard
import AdS4CFT3.D4CollectiveTripletGauge
import AdS4CFT3.D4CollectiveSingletGauge

/-! # Second-Goldstino singlet and triplet as finite-color operator subspaces

At N=d+2 define two observable spaces by *actual* double scalar
replacement on color determinants, distinguished by exchange of the
two Ward polarizations. The double-divergence reconstruction and
two marked color samples identify the two images, without quotienting
by a guessed kernel. The independent bulk analytic spaces are the
symmetric double-bivector section for the spin singlet and the
determinant-shifted moving vector section for each triplet weight.
The triple of triplet weights belongs to the external spin analysis.
They are not counted as three extra independent flavor fields. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveSecondSectors
open MvPolynomial
open D4CollectiveSymmetricCore (F P H pack unpack)
open D4CollectiveDoubleKoszul (Two Four)
open D4CollectiveSecondWard (raw alternated leftClosed)
open D4CollectiveSecondColorWard (ward coefficient)
open D4CollectiveColorBilinear (Tensor Ins observe)
open D4GoldstinoKoszul (skew pull)

def singlet (d : ℕ) : D4CollectiveSingletGauge.fixed d →ₗ[ℂ] Tensor d where
  toFun a:=unpack a.1
  map_add' a b:=by funext i j; exact (D4CollectiveSymmetricCore.map₂_unpack (fun (u v:H d)=>u+v) a.1 b.1 i j).symm
  map_smul' c a:=by funext i j; exact (D4CollectiveSymmetricCore.map_unpack (c • ·) a.1 i j).symm

def triplet (d : ℕ) : D4CollectiveTripletGauge.fixed d →ₗ[ℂ] Tensor d where
  toFun a:=skew a.1
  map_add' a b:=by funext i j; exact D4GoldstinoKoszul.skew_add _ _ i j
  map_smul' c a:=by funext i j; exact D4GoldstinoKoszul.skew_smul _ _ i j

def symOp (d : ℕ) := (observe d).comp (singlet d)
def altOp (d : ℕ) := (observe d).comp (triplet d)

theorem sym_injective (d : ℕ) : Function.Injective (symOp d) := by
  intro a b e; apply Subtype.ext
  have eq : unpack a.1=unpack b.1 := D4CollectiveColorBilinear.injective d e
  simpa only [D4CollectiveSymmetricCore.independent] using congrArg pack eq

theorem alt_injective (d : ℕ) : Function.Injective (altOp d) := by
  intro a b e; apply Subtype.ext
  have eq : skew a.1=skew b.1 := D4CollectiveColorBilinear.injective d e
  simpa only [D4GoldstinoKoszul.pull_skew] using congrArg pull eq

def evenSource (d : ℕ) (p : Four) : Prop :=
  (∀ i j k l,(p i j k l).IsHomogeneous (d+2)) ∧ (∀ i j k l,p i j k l=p k l i j)
def oddSource (d : ℕ) (p : Four) : Prop :=
  (∀ i j k l,(p i j k l).IsHomogeneous (d+2)) ∧ (∀ i j k l,p i j k l= -p k l i j)

theorem symmetric_source {d : ℕ} {p : Four} (h : evenSource d p) (i j : F) :
    raw (alternated p) i j=raw (alternated p) j i := by
  have eq:(fun a b c e=>p c e a b)=p := funext fun i=>funext fun j=>funext fun k=>funext fun l=>h.2 k l i j
  have S:=congrFun (congrFun (D4CollectiveSecondColorWard.exchange p) i) j
  simpa only [eq] using S

theorem skew_source {d : ℕ} {p : Four} (h : oddSource d p) (i j : F) :
    raw (alternated p) i j= -raw (alternated p) j i := by
  have eq:(fun a b c e=>p c e a b)=(-1:ℂ) • p := by
    funext i j k l; simp only [Pi.smul_apply,neg_smul,one_smul]; exact h.2 _ _ _ _
  have S:=congrFun (congrFun (D4CollectiveSecondColorWard.exchange p) i) j
  rw [eq,D4CollectiveSecondColorWard.raw_scale] at S
  simp only [Pi.smul_apply,neg_smul,one_smul] at S
  simpa only [neg_neg] using congrArg Neg.neg S

theorem pack_skew {d : ℕ} (a : Tensor d) (e : ∀ i j,a i j= -a j i) : skew (pull a)=a := by
  have diag (i : F) : a i i=0 := by
    apply Subtype.ext
    have h: (a i i).1= -(a i i).1 := congrArg Subtype.val (e i i)
    have z:(2:P)*(a i i).1=0 := by linear_combination h
    exact (mul_eq_zero.mp z).resolve_left (by norm_num)
  funext i j; fin_cases i <;> fin_cases j <;> first | rfl | exact (diag _).symm | exact (e _ _).symm

def generated (d : ℕ) (admissible : Four→Prop) : Set (Ins d→ℂ) :=
  {o | ∃ p,admissible p ∧ ward p=o}

theorem singlet_image (d : ℕ) :
    generated d (evenSource d)=(LinearMap.range (symOp d):Set (Ins d→ℂ)) := by
  ext o; constructor
  · rintro ⟨p,h,rfl⟩
    let s : Tensor d:=fun i j=>⟨_,D4CollectiveSecondColorWard.degree p h.1 i j⟩
    have sy (i j:F) : s i j=s j i:=Subtype.ext (symmetric_source h _ _)
    have eq:=D4CollectiveSymmetricCore.reconstruct s sy
    have fixed : pack s∈D4CollectiveSingletGauge.fixed d := by
      change leftClosed (fun i j=>(unpack (pack s) i j).1)
      rw [eq]; exact (D4CollectiveSecondWard.doubleWard_constraints p).1
    refine ⟨⟨pack s,fixed⟩,?_⟩
    funext Y; change D4CollectiveColorBilinear.measure d (unpack (pack s)) Y=ward p Y
    rw [eq,D4CollectiveSecondColorWard.ordered]; rfl
  · rintro ⟨a,rfl⟩
    let s:=D4CollectiveCurvatureSpace.phi a.1
    obtain ⟨p,deg,sy,hp⟩:=D4CollectiveSecondColorWard.generate_singlet
      s (D4CollectiveCurvatureSpace.phi_hom a.1) a.2 (D4CollectiveCurvatureSpace.phi_sym a.1)
    refine ⟨p,⟨deg,sy⟩,?_⟩; funext Y; rw [D4CollectiveSecondColorWard.ordered,hp]; rfl

theorem triplet_image (d : ℕ) :
    generated d (oddSource d)=(LinearMap.range (altOp d):Set (Ins d→ℂ)) := by
  ext o; constructor
  · rintro ⟨p,h,rfl⟩
    let s : Tensor d:=fun i j=>⟨_,D4CollectiveSecondColorWard.degree p h.1 i j⟩
    have sy (i j:F) : s i j= -s j i:=Subtype.ext (skew_source h _ _)
    have eq:=pack_skew s sy
    have fixed : pull s∈D4CollectiveTripletGauge.fixed d := by
      change leftClosed (fun i j=>(skew (pull s) i j).1)
      rw [eq]; exact (D4CollectiveSecondWard.doubleWard_constraints p).1
    refine ⟨⟨pull s,fixed⟩,?_⟩
    funext Y; change D4CollectiveColorBilinear.measure d (skew (pull s)) Y=ward p Y
    rw [eq,D4CollectiveSecondColorWard.ordered]; rfl
  · rintro ⟨a,rfl⟩
    let s:=D4CollectiveTripletGauge.form a.1
    obtain ⟨p,deg,sy,hp⟩:=D4CollectiveSecondColorWard.generate_triplet s
      (fun i j=>(skew a.1 i j).2) a.2 (D4CollectiveTripletGauge.form_alt a.1)
    refine ⟨p,⟨deg,sy⟩,?_⟩; funext Y; rw [D4CollectiveSecondColorWard.ordered,hp]; rfl

def singletDictionary (d : ℕ) :
    D4CollectiveCurvatureAnalytic.hol ((d+2:ℕ):ℤ) ≃ₗ[ℂ] LinearMap.range (symOp d) :=
  (D4CollectiveCurvatureAnalytic.equivalence (d+2)).symm.trans
    ((D4CollectiveSingletGauge.equivalence d).symm.trans (LinearEquiv.ofInjective _ (sym_injective d)))

def tripletDictionary (d : ℕ) :
    D4CollectiveAnalytic.TangentSections ((d+1:ℕ):ℤ) ≃ₗ[ℂ] LinearMap.range (altOp d) :=
  (D4CollectiveTripletGauge.equivalence d).symm.trans (LinearEquiv.ofInjective _ (alt_injective d))

theorem singlet_rank (d : ℕ) : Module.finrank ℂ (LinearMap.range (symOp d))=(d+1)*(d+2)*(d+5) := by
  rw [← (singletDictionary d).finrank_eq,D4CollectiveCurvatureAnalytic.rank]
  rw [show d+2-1=d+1 by omega]; ring

theorem triplet_rank (d : ℕ) : 2*Module.finrank ℂ (LinearMap.range (altOp d))=(d+1)*(d+3)*(d+4) := by
  rw [LinearMap.finrank_range_of_inj (alt_injective d)]
  exact D4CollectiveTripletGauge.rank d

end AdS4CFT3.D4CollectiveSecondSectors
#print axioms AdS4CFT3.D4CollectiveSecondSectors.singlet_image
#print axioms AdS4CFT3.D4CollectiveSecondSectors.tripletDictionary
