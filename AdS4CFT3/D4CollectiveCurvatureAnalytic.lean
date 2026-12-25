import AdS4CFT3.D4CollectiveAnalytic
import AdS4CFT3.D4CollectiveCurvatureMultiplicity

/-! # Punctured-frame sections of the two-bivector singlet

The constant volume form in ambient dimension four identifies tangent
bivectors with two-forms divisible by the moving projective covector.
We implement that algebraic duality without complex conjugation or a
metric; it is holomorphic in the hyperplane. We then identify actual
punctured holomorphic, exchange-symmetric double-form sections with the
polynomial resolution, proving the rank for the sections themselves.
The closure equation on the cone is pointwise, not an extra smoothness
or extension hypothesis at its origin. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveCurvatureAnalytic
open MvPolynomial
open D4CollectiveSymmetricCore (F P H)
open D4CollectiveDoubleKoszul (Four x Horizontal closed2)
open D4CollectiveCurvatureSpace (space x_hom)
open D4CollectiveAnalytic (realize zero_iff_vanish iota)
open D4GoldstinoLevels (sections)
open D4GoldstinoKoszul (skew pull)
open DibaryonSections (NZ C4)

/-- Volume-dual in the ordered (01,02,03,12,13,23) convention.
Its intermediate minus signs fix the relative orientation of the
coordinate 02,13 minors. No Hermitian star is meant. -/
def dual {A : Type*} [AddCommGroup A] (a : Fin 6 → A) : Fin 6 → A :=
  ![a 5,-a 4,a 3,a 2,-a 1,a 0]

theorem dual_involutive {A : Type*} [AddCommGroup A] (a : Fin 6 → A) :
    dual (dual a) = a := by
  funext u; fin_cases u <;> simp [dual]

theorem dual_add {A : Type*} [AddCommGroup A] (a b : Fin 6 → A) :
    dual (a+b) = dual a+dual b := by
  funext u; fin_cases u <;> simp [dual,add_comm]

theorem dual_smul {A : Type*} [AddCommGroup A] [Module ℂ A]
    (c : ℂ) (a : Fin 6 → A) : dual (c • a) = c • dual a := by
  funext u; fin_cases u <;> simp [dual]

def dualEquiv {A : Type*} [AddCommGroup A] [Module ℂ A] :
    (Fin 6 → A) ≃ₗ[ℂ] (Fin 6 → A) where
  toFun := dual
  invFun := dual
  left_inv := dual_involutive
  right_inv := dual_involutive
  map_add' := dual_add
  map_smul' := dual_smul

def wedgeAt (f : C4) (a : F → F → ℂ) (i j k : F) : ℂ :=
  f i*a j k-f j*a i k+f k*a i j

theorem dual_criterion (f : C4) (b : Fin 6 → ℂ) :
    (∀ j, iota f b j = 0) ↔ (∀ i j k, wedgeAt f (skew (dual b)) i j k = 0) := by
  let g := wedgeAt f (skew (dual b))
  have eq0 : g 1 2 3 = - iota f b 0 := by
    simp [g,wedgeAt,iota,dual,skew,Fin.sum_univ_four] <;> ring
  have eq1 : g 0 2 3 = iota f b 1 := by
    simp [g,wedgeAt,iota,dual,skew,Fin.sum_univ_four] <;> ring
  have eq2 : g 0 1 3 = - iota f b 2 := by
    simp [g,wedgeAt,iota,dual,skew,Fin.sum_univ_four] <;> ring
  have eq3 : g 0 1 2 = iota f b 3 := by
    simp [g,wedgeAt,iota,dual,skew,Fin.sum_univ_four] <;> ring
  have left (i j k : F) : g i j k = -g j i k := by
    simp only [g,wedgeAt,D4GoldstinoKoszul.skew_alt (dual b) j i]; ring
  have right (i j k : F) : g i j k = -g i k j := by
    simp only [g,wedgeAt,D4GoldstinoKoszul.skew_alt (dual b) k j]; ring
  have di (i j : F) : g i i j = 0 := by
    have a := left i i j; linear_combination a/2
  have dj (i j : F) : g i j j = 0 := by
    have a := right i j j; linear_combination a/2
  have dk (i j : F) : g i j i = 0 := by rw [left,dj,neg_zero]
  constructor
  · intro h i j k
    change g i j k = 0
    have p : g 1 2 3=0 := by simp [eq0,h]
    have q : g 0 2 3=0 := by simp [eq1,h]
    have r : g 0 1 3=0 := by simp [eq2,h]
    have s : g 0 1 2=0 := by simp [eq3,h]
    have sorted (a b c : F) (ab : a ≤ b) (bc : b ≤ c) : g a b c=0 := by
      by_cases e : a=b
      · subst b; exact di a c
      by_cases e' : b=c
      · subst c; exact dj a b
      have table : ∀ a b c : Fin 4, a≤b → b≤c → a≠b → b≠c →
          (a=0 ∧ b=1 ∧ c=2) ∨ (a=0 ∧ b=1 ∧ c=3) ∨
          (a=0 ∧ b=2 ∧ c=3) ∨ (a=1 ∧ b=2 ∧ c=3) := by decide
      have tr : (a=0 ∧ b=1 ∧ c=2) ∨ (a=0 ∧ b=1 ∧ c=3) ∨
          (a=0 ∧ b=2 ∧ c=3) ∨ (a=1 ∧ b=2 ∧ c=3) := table a b c ab bc e e'
      rcases tr with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
      all_goals assumption
    by_cases ij : i≤j
    · by_cases jk : j≤k
      · exact sorted _ _ _ ij jk
      · by_cases ik : i≤k
        · rw [right i j k,sorted i k j ik (le_of_not_ge jk),neg_zero]
        · rw [right i j k,left i k j,sorted k i j (le_of_not_ge ik) ij]; simp
    · by_cases ik : i≤k
      · rw [left i j k,sorted j i k (le_of_not_ge ij) ik,neg_zero]
      · by_cases jk : j≤k
        · rw [left i j k,right j i k,sorted j k i jk (le_of_not_ge ik)]; simp
        · rw [left i j k,right j i k,left j k i,sorted k j i (le_of_not_ge jk) (le_of_not_ge ij)]; simp
  · intro h j
    change ∀ i j k, g i j k=0 at h
    fin_cases j
    · simpa [h] using eq0.symm
    · simpa [h] using eq1.symm
    · simpa [h] using eq2.symm
    · simpa [h] using eq3.symm

abbrev Field (d : ℤ) := F → F → F → F → sections d

structure Pointwise (d : ℤ) (r : Field d) : Prop where
  alternating : ∀ i j k l, r i j k l = - r j i k l
  exchange : ∀ i j k l, r i j k l = r k l i j
  horizontal : ∀ (z : NZ) k l i j t,
    wedgeAt z.1 (fun u v=>(r u v k l).1 z) i j t=0

def hol (d : ℤ) : Submodule ℂ (Field d) where
  carrier := {r | Pointwise d r}
  zero_mem' := {
    alternating := by intros; simp
    exchange := by intros; rfl
    horizontal := by intros; simp [wedgeAt] }
  add_mem' := by
    intro a b ha hb
    refine ⟨?_,?_,?_⟩
    · intro i j k l
      change a i j k l+b i j k l = -(a j i k l+b j i k l)
      rw [ha.alternating,hb.alternating]; abel
    · intro i j k l
      exact congrArg₂ (·+·) (ha.exchange i j k l) (hb.exchange i j k l)
    · intro z k l i j t
      have e := ha.horizontal z k l i j t
      have e' := hb.horizontal z k l i j t
      change z.1 i*((a j t k l).1 z+(b j t k l).1 z)-
        z.1 j*((a i t k l).1 z+(b i t k l).1 z)+
        z.1 t*((a i j k l).1 z+(b i j k l).1 z)=0
      unfold wedgeAt at e e'; linear_combination e+e'
  smul_mem' := by
    intro c a ha
    refine ⟨?_,?_,?_⟩
    · intro i j k l; exact (congrArg (c • ·) (ha.alternating i j k l)).trans (smul_neg _ _)
    · intro i j k l; exact congrArg (c • ·) (ha.exchange i j k l)
    · intro z k l i j t
      have e := ha.horizontal z k l i j t
      change z.1 i*(c*(a j t k l).1 z)-z.1 j*(c*(a i t k l).1 z)+
        z.1 t*(c*(a i j k l).1 z)=0
      unfold wedgeAt at e; linear_combination c*e

def extend (n : ℕ) (r : Field n) (i j k l : F) : P :=
  ((realize n).symm (r i j k l)).1

theorem extend_hom (n : ℕ) (r : Field n) (i j k l : F) :
    (extend n r i j k l).IsHomogeneous n := ((realize n).symm _).2

theorem extend_at (n : ℕ) (r : Field n) (z : NZ) (i j k l : F) :
    eval z.1 (extend n r i j k l) = (r i j k l).1 z :=
  congrArg (fun (s:sections n)=>s.1 z) ((realize n).apply_symm_apply (r i j k l))

theorem extend_horizontal (n : ℕ) {r : Field n} (h : Pointwise n r) :
    Horizontal n (extend n r) := by
  refine ⟨extend_hom n r,?_,?_,?_⟩
  · intro i j k l; simp only [extend,h.alternating i j k l,map_neg,Submodule.coe_neg]
  · intro i j k l; simp only [extend,h.exchange i j k l]
  · intro k l i j t
    let w : H (n+1) := ⟨x i*extend n r j t k l-x j*extend n r i t k l+
      x t*extend n r i j k l,(H (n+1)).add_mem ((H (n+1)).sub_mem
        (x_hom (extend_hom n r j t k l) _) (x_hom (extend_hom n r i t k l) _))
        (x_hom (extend_hom n r i j k l) _)⟩
    have z : w=0 := (zero_iff_vanish (n+1) w).2 fun z => by
      simpa only [w,map_add,map_sub,map_mul,x,eval_X,extend_at,wedgeAt] using
        h.horizontal z k l i j t
    exact congrArg Subtype.val z

def state (n : ℕ) (r : space n) (i j k l : F) : sections n :=
  realize n ⟨r.1 i j k l,r.2.homogeneous i j k l⟩

theorem state_pointwise (n : ℕ) (r : space n) : Pointwise n (state n r) := by
  refine ⟨?_,?_,?_⟩
  · intro i j k l
    rw [state,state,← map_neg]; apply congrArg (realize n)
    apply Subtype.ext
    exact r.2.alternating i j k l
  · intro i j k l
    apply congrArg (realize n)
    exact Subtype.ext (r.2.exchange i j k l)
  · intro z k l i j t
    have a := congrArg (eval z.1) (r.2.closed k l i j t)
    simpa only [wedgeAt,state,D4CollectiveAnalytic.realize_apply,map_add,
      map_sub,map_mul,map_zero,x,eval_X] using a

def equivalence (n : ℕ) : space n ≃ₗ[ℂ] hol n where
  toFun r := ⟨state n r,state_pointwise n r⟩
  invFun r := ⟨extend n r.1,extend_horizontal n r.2⟩
  left_inv r := by
    apply Subtype.ext; funext i j k l
    exact congrArg Subtype.val ((realize n).symm_apply_apply _)
  right_inv r := by
    apply Subtype.ext; funext i j k l
    exact (realize n).apply_symm_apply (r.1 i j k l)
  map_add' a b := by
    apply Subtype.ext; funext i j k l
    change realize n ⟨a.1 i j k l+b.1 i j k l,_⟩ = state n a i j k l + state n b i j k l
    rw [state,state,← map_add]; rfl
  map_smul' c a := by
    apply Subtype.ext; funext i j k l
    change realize n ⟨c • a.1 i j k l,_⟩ = c • state n a i j k l
    rw [state,← map_smul]; rfl

theorem rank (n : ℕ) : Module.finrank ℂ (hol n) = n*(n-1)*(n+3) := by
  rw [← (equivalence n).finrank_eq]
  exact D4CollectiveCurvatureMultiplicity.rank n

end AdS4CFT3.D4CollectiveCurvatureAnalytic
#print axioms AdS4CFT3.D4CollectiveCurvatureAnalytic.dual_criterion
#print axioms AdS4CFT3.D4CollectiveCurvatureAnalytic.rank
