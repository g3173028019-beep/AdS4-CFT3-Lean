import AdS4CFT3.AdSSymplectic
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.NoncommRing

/-! The real orthosymplectic Lie superalgebra on an internal Euclidean
space and the actual four-dimensional AdS symplectic spinor. Homogeneous
elements are concrete block matrices. Closure, odd brackets and all
homogeneous Jacobi identities are calculated in the associative matrix
algebra; no odd bracket is imposed through an abstract OSp axiom. -/
noncomputable section
namespace AdS4CFT3.Orthosymplectic
open GravitinoClifford AdSSymplectic

def superBracket {A : Type*} [Ring A] (p q : Bool) (a b : A) : A :=
  if p && q then a*b+b*a else a*b-b*a

theorem super_antisymmetric {A : Type*} [Ring A] (p q : Bool) (a b : A) :
    superBracket p q a b = if p && q then superBracket q p b a else -superBracket q p b a := by
  cases p <;> cases q <;> simp [superBracket] <;> abel

/-- The signed derivation form is the super-Jacobi identity. -/
theorem super_Jacobi {A : Type*} [Ring A] (p q r : Bool) (a b c : A) :
    superBracket p (q.xor r) a (superBracket q r b c) =
      superBracket (p.xor q) r (superBracket p q a b) c +
      (if p && q then -superBracket q (p.xor r) b (superBracket p r a c)
       else superBracket q (p.xor r) b (superBracket p r a c)) := by
  cases p <;> cases q <;> cases r <;> simp [superBracket,Bool.xor] <;> noncomm_ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Internal (ι : Type*) := Matrix ι ι ℝ
abbrev Odd (ι : Type*) := Matrix Fiber ι ℝ
abbrev Full (ι : Type*) := Matrix (ι ⊕ Fiber) (ι ⊕ Fiber) ℝ

def embedEven (A : Internal ι) (D : RMat) : Full ι := Matrix.fromBlocks A 0 0 D
def embedOdd (Q : Odd ι) : Full ι := Matrix.fromBlocks 0 (-(Q.transpose*Ω)) Q 0

def homogeneous : Bool → Full ι → Prop
  | false,M => ∃ A D, A.transpose= -A ∧ IsSymplecticLie D ∧ M=embedEven A D
  | true,M => ∃ Q, M=embedOdd Q

def ri (Q P : Odd ι) : Internal ι := -(Q.transpose*Ω*P + P.transpose*Ω*Q)
def ad (Q P : Odd ι) : RMat := -(Q*P.transpose+P*Q.transpose)*Ω

theorem ri_skew (Q P : Odd ι) : (ri Q P).transpose= -(ri Q P) := by
  simp only [ri,Matrix.transpose_neg,Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_transpose,
    omega_skew,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc];abel

theorem ad_symplectic (Q P : Odd ι) : IsSymplecticLie (ad Q P) := by
  unfold IsSymplecticLie ad
  simp only [Matrix.transpose_mul,Matrix.transpose_add,Matrix.transpose_neg,Matrix.transpose_transpose,
    omega_skew,Matrix.neg_mul,Matrix.mul_neg,neg_neg,Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc]
  abel

theorem even_even (A B : Internal ι) (D E : RMat) :
    superBracket false false (embedEven A D) (embedEven B E) =
      embedEven (A*B-B*A) (D*E-E*D) := by
  simp [superBracket,embedEven,Matrix.fromBlocks_multiply,sub_eq_add_neg,Matrix.fromBlocks_neg,Matrix.fromBlocks_add]

theorem even_odd (A : Internal ι) (D : RMat) (Q : Odd ι)
    (hA : A.transpose= -A) (hD : IsSymplecticLie D) :
    superBracket false true (embedEven A D) (embedOdd Q) = embedOdd (D*Q-Q*A) := by
  have hd : D.transpose*Ω= -(Ω*D) := eq_neg_of_add_eq_zero_left hD
  simp only [superBracket,embedEven,embedOdd,Bool.false_and,Bool.false_eq_true,if_false,Matrix.fromBlocks_multiply,
    Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,sub_eq_add_neg,Matrix.fromBlocks_neg,Matrix.fromBlocks_add,
    neg_zero,Matrix.transpose_add,Matrix.transpose_neg,Matrix.transpose_mul,hA,
    Matrix.add_mul,Matrix.neg_mul,Matrix.mul_neg,neg_neg]
  congr 1
  simp only [Matrix.mul_assoc,hd,Matrix.mul_neg,neg_neg];abel

theorem odd_odd (Q P : Odd ι) :
    superBracket true true (embedOdd Q) (embedOdd P)=embedEven (ri Q P) (ad Q P) := by
  simp only [superBracket,Bool.true_and,if_true,embedOdd,embedEven,ri,ad,Matrix.fromBlocks_multiply,
    Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,Matrix.fromBlocks_add,
    Matrix.neg_mul,Matrix.mul_neg,Matrix.add_mul,Matrix.mul_assoc]
  congr 1 <;> abel

private theorem symplectic_prod (D E : RMat) (hD : IsSymplecticLie D) (hE : IsSymplecticLie E) :
    (D*E).transpose*Ω=Ω*(E*D) := by
  have hd : D.transpose*Ω= -(Ω*D):=eq_neg_of_add_eq_zero_left hD
  have he : E.transpose*Ω= -(Ω*E):=eq_neg_of_add_eq_zero_left hE
  rw [Matrix.transpose_mul,Matrix.mul_assoc,hd,Matrix.mul_neg,←Matrix.mul_assoc,he,
    Matrix.neg_mul,neg_neg,Matrix.mul_assoc]

private theorem even_commutators (A B : Internal ι) (D E : RMat)
    (hA:A.transpose= -A) (hB:B.transpose= -B) (hD:IsSymplecticLie D) (hE:IsSymplecticLie E) :
    (A*B-B*A).transpose= -(A*B-B*A) ∧ IsSymplecticLie (D*E-E*D) := by
  constructor
  · simp [Matrix.transpose_mul,hA,hB]
  · unfold IsSymplecticLie
    rw [Matrix.transpose_sub,Matrix.sub_mul,symplectic_prod D E hD hE,symplectic_prod E D hE hD,Matrix.mul_sub];abel

theorem odd_neg (Q : Odd ι) : -embedOdd Q=embedOdd (-Q) := by
  simp [embedOdd,Matrix.fromBlocks_neg]

theorem closed (p q : Bool) (A B : Full ι) (hA : homogeneous p A) (hB : homogeneous q B) :
    homogeneous (p.xor q) (superBracket p q A B) := by
  cases p <;> cases q
  · obtain ⟨a,d,ha,hd,rfl⟩:=hA;obtain ⟨b,e,hb,he,rfl⟩:=hB
    obtain ⟨h1,h2⟩:=even_commutators a b d e ha hb hd he
    exact ⟨_,_,h1,h2,even_even a b d e⟩
  · obtain ⟨a,d,ha,hd,rfl⟩:=hA;obtain ⟨b,rfl⟩:=hB
    exact ⟨_,even_odd a d b ha hd⟩
  · obtain ⟨a,rfl⟩:=hA;obtain ⟨b,e,hb,he,rfl⟩:=hB
    refine ⟨-(e*a-a*b),?_⟩
    rw [super_antisymmetric,even_odd b e a hb he];exact odd_neg _
  · obtain ⟨a,rfl⟩:=hA;obtain ⟨b,rfl⟩:=hB
    exact ⟨_,_,ri_skew a b,ad_symplectic a b,odd_odd a b⟩

end AdS4CFT3.Orthosymplectic
#print axioms AdS4CFT3.Orthosymplectic.closed
#print axioms AdS4CFT3.Orthosymplectic.super_Jacobi
