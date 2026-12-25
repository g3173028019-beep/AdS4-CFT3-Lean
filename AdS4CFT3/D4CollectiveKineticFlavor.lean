import AdS4CFT3.D4CollectiveSupercurrentColor
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! # Flavor singlet without complexifying the physical SU(4)

A matrix of weights between a fundamental and a dual fundamental
is a flavor singlet iff it is scalar. We prove this from explicit
compact determinant-one rotations: double sign changes force all
off-diagonal coefficients to vanish and signed two-coordinate
swaps force all four diagonal weights to agree. No assumption of
invariance under nonunitary transvections is required. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveKineticFlavor
open D4CollectiveSupercurrentColor (F Fl)
open Matrix
def phase (i p : F) : ℂ := if p=i then -1 else 1
def mark (i : F) : Fl := diagonal (phase i)
def exchange (i j : F) : Fl := (Equiv.swap i j).permMatrix ℂ
def flipPair (i j : F) : Fl := mark i*mark j
def signedSwap (i j : F) : Fl := mark i*exchange i j
def IsSU (g : Fl) : Prop := g.conjTranspose*g=1 ∧ g.det=1

theorem mark_det (i : F) : (mark i).det= -1 := by
  simp [mark,phase,det_diagonal,Fintype.prod_ite_eq']

theorem mark_unitary (i : F) : (mark i).conjTranspose*mark i=1 := by
  rw [mark,diagonal_conjTranspose,diagonal_mul_diagonal]
  ext a b
  by_cases ab:a=b
  · subst b;by_cases z:a=i <;> simp [phase,z]
  · simp [diagonal_apply_ne _ ab,Matrix.one_apply_ne ab]

theorem exchange_det {i j : F} (h : i≠j) : (exchange i j).det= -1 := by
  simp [exchange,det_permutation,Equiv.Perm.sign_swap h]

theorem exchange_unitary (i j : F) : (exchange i j).conjTranspose*exchange i j=1 := by
  rw [exchange,Matrix.conjTranspose_permMatrix,← Matrix.permMatrix_mul]
  simp

theorem unitary_product {g h : Fl} (G : g.conjTranspose*g=1) (H : h.conjTranspose*h=1) :
    (g*h).conjTranspose*(g*h)=1 := by
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc g.conjTranspose,G,Matrix.one_mul,H]

theorem flips_special (i j : F) : IsSU (flipPair i j) := by
  refine ⟨unitary_product (mark_unitary i) (mark_unitary j),?_⟩
  rw [flipPair,det_mul,mark_det,mark_det];norm_num

theorem swaps_special {i j : F} (h : i≠j) : IsSU (signedSwap i j) := by
  refine ⟨unitary_product (mark_unitary i) (exchange_unitary i j),?_⟩
  rw [signedSwap,det_mul,mark_det,exchange_det h];norm_num

def Invariant (M : Fl) : Prop := ∀ g,IsSU g → Commute g M

theorem enough_indices : ∀ i j : F,∃ k : F,i≠k ∧ j≠k := by decide

theorem offdiagonal {M : Fl} (e : Invariant M) {i j : F} (h : i≠j) : M i j=0 := by
  obtain ⟨k,ik,jk⟩:=enough_indices i j
  have atIJ:=congrFun (congrFun (e (flipPair i k) (flips_special i k)).eq i) j
  simp only [flipPair,mark,diagonal_mul_diagonal,diagonal_mul,mul_diagonal,Pi.mul_apply,phase,
    if_pos rfl,if_neg ik,if_neg h.symm,if_neg jk] at atIJ
  norm_num at atIJ
  linear_combination -atIJ/2

theorem is_diagonal {M : Fl} (e : Invariant M) : M=diagonal fun i=>M i i := by
  ext i j
  by_cases h:i=j
  · subst j;simp
  · rw [diagonal_apply_ne _ h];exact offdiagonal e h

theorem swap_entry (i j : F) : exchange i j i j=1 := by
  simp [exchange,Equiv.Perm.permMatrix,PEquiv.toMatrix_apply]

theorem diagonal_equal {M : Fl} (e : Invariant M) (i j : F) : M i i=M j j := by
  by_cases ij:i=j
  · subst j;rfl
  have c:=(e (signedSwap i j) (swaps_special ij)).eq
  have E:=is_diagonal e
  let d:F→ℂ:=fun a=>M a a
  change M=diagonal d at E
  rw [E] at c
  have atIJ:=congrFun (congrFun c i) j
  simp only [mul_diagonal,diagonal_mul,signedSwap,mark,phase,if_pos rfl,swap_entry,
    neg_mul,one_mul,mul_one,mul_neg] at atIJ
  norm_num at atIJ
  change d i=d j
  exact atIJ.symm

theorem compact_singlet (M : Fl) : Invariant M ↔ ∃ c : ℂ,M=c • (1:Fl) := by
  constructor
  · intro e;refine ⟨M 0 0,?_⟩;ext i j
    by_cases h:i=j
    · subst j;simpa using diagonal_equal e i 0
    · simp [Matrix.one_apply_ne h,offdiagonal e h]
  · rintro ⟨c,rfl⟩ g _
    change g*(c • (1:Fl))=(c • (1:Fl))*g
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]

/-- Flavor pairing with a possible mixing matrix between the two
slots. The scalar endomorphism is the usual single trace. -/
def pairing (M : Fl) (x y : F→ℂ) := y ⬝ᵥ (M*ᵥx)

theorem pairing_faithful {A B : Fl} (e : ∀ x y,pairing A x y=pairing B x y) : A=B := by
  ext i j
  have h:=e (Pi.single j 1) (Pi.single i 1)
  simpa [pairing,single_dotProduct,Matrix.mulVec_single_one] using h

/-- For a unitary g, the inverse transpose on the dual slot
is the entrywise complex conjugate. We write it as (g†)ᵀ. -/
theorem pairing_response (M g : Fl) (x y : F→ℂ) :
    pairing M (g*ᵥx) (g.conjTranspose.transpose*ᵥy)=
      pairing (g.conjTranspose*M*g) x y := by
  simp only [pairing,Matrix.mulVec_mulVec]
  rw [dotProduct_comm,Matrix.dotProduct_transpose_mulVec,dotProduct_comm,
    Matrix.mulVec_mulVec,Matrix.mul_assoc]
  exact dotProduct_comm _ _

theorem measured_iff (M : Fl) :
    (∀ g,IsSU g → ∀ x y,pairing M (g*ᵥx) (g.conjTranspose.transpose*ᵥy)=pairing M x y) ↔
      ∃ c : ℂ,M=c • (1:Fl) := by
  rw [← compact_singlet]
  constructor
  · intro h g G
    have q:g.conjTranspose*M*g=M:=pairing_faithful fun x y=>by
      rw [← pairing_response];exact h g G x y
    have U:=mul_eq_one_comm.mp G.1
    have q':=congrArg (g*·) q
    simp only [← Matrix.mul_assoc,U,Matrix.one_mul] at q'
    exact q'.symm
  · intro h g G x y
    rw [pairing_response,Matrix.mul_assoc,← (h g G).eq,← Matrix.mul_assoc,G.1,Matrix.one_mul]

end AdS4CFT3.D4CollectiveKineticFlavor
#print axioms AdS4CFT3.D4CollectiveKineticFlavor.compact_singlet
#print axioms AdS4CFT3.D4CollectiveKineticFlavor.measured_iff
