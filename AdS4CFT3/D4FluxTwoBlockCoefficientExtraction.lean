import AdS4CFT3.D4FluxAnyRankWeylCoefficientSpace

/-! # Extracting one occupied magnetic block from a joint polynomial

Distinct GNO eigenvalues leave independent residual gauge factors
but general allowed insertions may initially mix both sets of scalar
matrix entries in every monomial. We extend the left diagonal
coefficient operation *over the polynomial ring of the right color*.
Thus a left unordered occupation extracts a genuine right-block
polynomial, not an arbitrary coefficient function of the other field.
This is the step needed before invoking the single-block dictionary. -/
noncomputable section
namespace AdS4CFT3.D4FluxTwoBlockCoefficientExtraction
open MvPolynomial Matrix Complex
open D4FluxTwoFlavorColorLaw (P Ind inputs first second packs law val)
open D4FluxAnyRankDiagonalWeights (Labels restrict)
open D4FluxAnyRankWeylCoefficientSpace (States representative ex amp space)
abbrev Joint (n m:ℕ):=MvPolynomial (Ind n⊕Ind m) ℂ
def sliceR {n m:ℕ} (F:Joint n m) (y:Ind m→ℂ):P n:=eval₂Hom C (Sum.elim X (fun k=>C (y k))) F
def sliceL {n m:ℕ} (F:Joint n m) (x:Ind n→ℂ):P m:=eval₂Hom C (Sum.elim (fun k=>C (x k)) X) F
def jointValue {n m:ℕ} (F:Joint n m) (x:Ind n→ℂ) (y:Ind m→ℂ):ℂ:=eval (Sum.elim x y) F
theorem at_right {n m:ℕ} (F:Joint n m) (x:Ind n→ℂ) (y:Ind m→ℂ):
    eval x (sliceR F y)=jointValue F x y := by
  unfold sliceR jointValue;rw [map_eval₂Hom];congr 2
  · ext;simp
  · funext a;cases a <;>simp
theorem at_left {n m:ℕ} (F:Joint n m) (x:Ind n→ℂ) (y:Ind m→ℂ):
    eval y (sliceL F x)=jointValue F x y := by
  unfold sliceL jointValue;rw [map_eval₂Hom];congr 2
  · ext;simp
  · funext a;cases a <;>simp
def leftVar {n m:ℕ} (a:Ind n):MvPolynomial (Labels n) (P m):=
    if a.2.1=a.2.2 then X (a.1,a.2.1) else 0
def colored {n m:ℕ} (F:Joint n m):MvPolynomial (Labels n) (P m):=
    eval₂Hom (C.comp C) (Sum.elim leftVar (fun k=>C (X k))) F
def extract {n m p:ℕ} (F:Joint n m) (s:States n p):P m:=(colored F).coeff (ex (representative s))
theorem color_eval {n m:ℕ} (F:Joint n m) (y:Ind m→ℂ):
    MvPolynomial.map (eval y) (colored F)=restrict (sliceR F y) := by
  induction F using MvPolynomial.induction_on with
  | C c=>simp [colored,sliceR,restrict]
  | add P Q h g=>simpa [colored,sliceR,restrict,map_add] using congrArg₂ (·+·) h g
  | mul_X F i IH=>
    have d (a:Ind n⊕Ind m):MvPolynomial.map (eval y) (colored (X a))=restrict (sliceR (X a) y):=by
      cases a with
      | inl l=>by_cases e:l.2.1=l.2.2 <;>simp [colored,leftVar,sliceR,restrict,e]
      | inr r=>simp [colored,leftVar,sliceR,restrict]
    simpa [colored,sliceR,restrict,map_mul] using congrArg₂ (·*·) IH (d i)
theorem extraction {n m p:ℕ} (F:Joint n m) (s:States n p) (y:Ind m→ℂ):
    eval y (extract F s)=(restrict (sliceR F y)).coeff (ex (representative s)) := by
  rw [←color_eval];simp [extract,MvPolynomial.coeff_map]
structure Correct {n m:ℕ} (p q:ℕ) (F:Joint n m):Prop where
  left:∀y:Ind m→ℂ,law p (sliceR F y)
  right:∀x:Ind n→ℂ,law q (sliceL F x)
theorem right_polynomial_identity {n m p q:ℕ} {F:Joint n m} (C0:Correct p q F)
    (U V:ABJM.UN m) (A B:ABJM.ColorMatrix m):
    sliceR F (inputs (ABJM.bifundamental (U,V) A) (ABJM.bifundamental (U,V) B))=
      D4FluxGNOStackBifundamental.character U V^q • sliceR F (inputs A B) := by
  apply MvPolynomial.funext;intro x
  simp only [MvPolynomial.smul_eq_C_mul,map_mul,eval_C,at_right]
  have q:=C0.right x U V A B
  simpa only [val,at_left] using q
theorem right_charge {n m p q:ℕ} {F:Joint n m} (C0:Correct p q F) (s:States n p):
    law q (extract F s) := by
  intro U V A B
  simp only [val,extraction,right_polynomial_identity C0]
  simp [restrict,MvPolynomial.smul_eq_C_mul,MvPolynomial.coeff_C_mul]
  rw [←map_pow,MvPolynomial.coeff_C_mul]
theorem left_coordinate {n m p q:ℕ} {F:Joint n m} (C0:Correct p q F) (s:States n p) (y:Ind m→ℂ):
    amp (⟨sliceR F y,C0.left y⟩:space n p) s=eval y (extract F s):=(extraction F s y).symm
end AdS4CFT3.D4FluxTwoBlockCoefficientExtraction
#print axioms AdS4CFT3.D4FluxTwoBlockCoefficientExtraction.right_charge
