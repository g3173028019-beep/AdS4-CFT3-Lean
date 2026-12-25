import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-! # Sharp finite-rank bound on pure determinant insertions

Given q independently labeled marker sources, the polarized color
determinant is a multivariate polynomial of total source degree at
most the color rank N. Thus every source response of order >N
vanishes *identically* (not just at zero), including repeated
directions and arbitrary singular base matrices. Diagonal color
experiments at rank q+r attain the full square-free mixed response
of order q. This obstruction concerns pure scalar replacements,
not terms in a supercharge action that also transforms the fermions. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveColorOrder
open MvPolynomial Matrix
abbrev Params (q : ℕ) := MvPolynomial (Fin q) ℂ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def pencil {q n : ℕ} (Z : Mat n) (U : Fin q→Mat n) : Matrix (Fin n) (Fin n) (Params q) :=
  fun i j=>C (Z i j)+∑ a,C (U a i j)*X a

def response {q n : ℕ} (Z : Mat n) (U : Fin q→Mat n) := (pencil Z U).det

theorem at_sources {q n : ℕ} (Z : Mat n) (U : Fin q→Mat n) (t : Fin q→ℂ) :
    eval t (response Z U)=(Z+∑ a,t a • U a).det := by
  rw [response,RingHom.map_det]; apply congrArg Matrix.det
  apply Matrix.ext; intro i j; simp [pencil,Matrix.sum_apply,smul_eq_mul,mul_comm]

theorem affine_degree {q n : ℕ} (Z : Mat n) (U : Fin q→Mat n) (i j : Fin n) :
    (pencil Z U i j).totalDegree≤1 := by
  apply (totalDegree_add _ _).trans
  apply max_le
  · simp
  · apply totalDegree_finsetSum_le; intro a _
    exact (totalDegree_mul _ _).trans (by simp)

theorem bound {q n : ℕ} (Z : Mat n) (U : Fin q→Mat n) : (response Z U).totalDegree≤n := by
  rw [response,Matrix.det_apply']; apply totalDegree_finsetSum_le; intro σ _
  apply (totalDegree_mul _ _).trans
  have sg : (((Equiv.Perm.sign σ:ℤ):Params q)).totalDegree=0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
  rw [sg,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  calc (∑ i,(pencil Z U (σ i) i).totalDegree) ≤ ∑ _i:Fin n,1 := Finset.sum_le_sum fun i _=>affine_degree Z U _ _
       _ = n := by simp

abbrev Mon (q : ℕ) := Fin q→₀ℕ
def all (q : ℕ) : Mon q := Finsupp.equivFunOnFinite.symm (fun _=>1)

@[simp] theorem all_entry (q : ℕ) (i : Fin q) : all q i=1 := rfl

theorem all_support (q : ℕ) : (all q).support=Finset.univ := by
  ext i; simp [Finsupp.mem_support_iff]

theorem all_degree (q : ℕ) : (all q).degree=q := by simp [Finsupp.degree_eq_sum]

def mixed {q n : ℕ} (Z : Mat n) (U : Fin q→Mat n) := (response Z U).coeff (all q)

theorem order_obstruction {q n : ℕ} (hq : n<q) (Z : Mat n) (U : Fin q→Mat n) :
    mixed Z U=0 := by
  apply coeff_eq_zero_of_totalDegree_lt
  rw [all_support]; simpa using (lt_of_le_of_lt (bound Z U) hq)

def counts {q : ℕ} : List (Fin q)→Mon q
  | []=>0
  | a::s=>Finsupp.single a 1+counts s

def differentiate {q : ℕ} : List (Fin q)→Params q→Params q
  | [],p=>p
  | a::s,p=>pderiv a (differentiate s p)

theorem counts_degree {q : ℕ} (s : List (Fin q)) : (counts s).degree=s.length := by
  induction s with
  | nil =>simp [counts]
  | cons a s ih=>simp [counts,map_add,Finsupp.degree_single,ih,Nat.add_comm]

theorem shifted_support {q : ℕ} (s : List (Fin q)) (p : Params q) (m : Mon q)
    (nz : (differentiate s p).coeff m≠0) : p.coeff (m+counts s)≠0 := by
  induction s generalizing m with
  | nil=>simpa [counts,differentiate] using nz
  | cons a s ih=>
    have eq: (differentiate (a::s) p).coeff m=
        (differentiate s p).coeff (m+Finsupp.single a 1)*((m a:ℂ)+1) := coeff_pderiv _ _
    rw [eq] at nz
    simpa only [counts,add_assoc] using ih (m+Finsupp.single a 1) (left_ne_zero_of_mul nz)

theorem derivative_obstruction {q n : ℕ} (Z : Mat n) (U : Fin q→Mat n)
    (s : List (Fin q)) (high : n<s.length) :
    differentiate s (response Z U)=0 := by
  apply MvPolynomial.ext; intro m
  change (differentiate s (response Z U)).coeff m=0
  by_contra nz
  have nonzero:=shifted_support s (response Z U) m nz
  have lower:=MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr nonzero)
  have deg:(m+counts s).degree≤(response Z U).totalDegree := lower
  rw [map_add,counts_degree] at deg
  have upper:=bound Z U; omega

/-- The oriented volume of q independently variable diagonal colors
realizes the square-free response even at its minimal permitted rank. -/
def base (q n : ℕ) : Mat n := diagonal (fun i=>if q ≤ i.val then 1 else 0)
def mark (q n : ℕ) (a : Fin q) : Mat n := diagonal (fun i=>if i.val=a.val then 1 else 0)

def diagonalEntry (q n : ℕ) (i : Fin n) : Params q :=
  if h:i.val<q then X ⟨i.val,h⟩ else 1

theorem diagonal_pencil (q n : ℕ) :
    pencil (base q n) (mark q n)=diagonal (diagonalEntry q n) := by
  apply Matrix.ext; intro i j
  by_cases same:i=j
  · subst j
    by_cases inside:i.val<q
    · let k : Fin q:=⟨i.val,inside⟩
      have iff (a:Fin q) : i.val=a.val ↔ k=a := by change k.val=a.val ↔ k=a; exact Fin.ext_iff.symm
      simp [pencil,base,mark,diagonalEntry,inside,not_le_of_gt inside,iff,k,
        apply_ite,ite_mul]
    · have none (a:Fin q) : i.val≠a.val := by intro h; exact inside (h ▸ a.isLt)
      simp [pencil,base,mark,diagonalEntry,inside,le_of_not_gt inside,none]
  · simp [pencil,base,mark,Matrix.diagonal_apply_ne _ same]

theorem diagonal_response (q r : ℕ) :
    response (base q (q+r)) (mark q (q+r))=∏ a:Fin q,X a := by
  rw [response,diagonal_pencil,Matrix.det_diagonal,Fin.prod_univ_add]
  have first (i : Fin q) : diagonalEntry q (q+r) (Fin.castAdd r i)=X i := by
    simp [diagonalEntry,i.isLt]
  have second (i : Fin r) : diagonalEntry q (q+r) (Fin.natAdd q i)=1 := by
    simp [diagonalEntry]
  simp only [first,second,Finset.prod_const_one,mul_one]

theorem sharp (q r : ℕ) : mixed (base q (q+r)) (mark q (q+r))=1 := by
  rw [mixed,diagonal_response]
  have prod : (∏ a:Fin q,X (R:=ℂ) a)=monomial (all q) 1 := by
    simpa only [all_support,all_entry,pow_one] using
      (prod_X_pow_eq_monomial (R:=ℂ) (s:=all q))
  rw [prod]; simp

theorem all_orders (q n : ℕ) :
    (∃ (Z : Mat n) (U : Fin q→Mat n),mixed Z U≠0) ↔ q≤n := by
  constructor
  · rintro ⟨Z,U,h⟩; by_contra! bad; exact h (order_obstruction bad _ _)
  · intro h
    obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le h
    exact ⟨base q _,mark q _,by rw [sharp];norm_num⟩

end AdS4CFT3.D4CollectiveColorOrder
#print axioms AdS4CFT3.D4CollectiveColorOrder.derivative_obstruction
#print axioms AdS4CFT3.D4CollectiveColorOrder.all_orders
