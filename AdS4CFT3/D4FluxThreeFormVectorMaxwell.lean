import AdS4CFT3.D4FluxThreeFormVectorGauge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # The complete Maxwell equation for the coexact-2-form C₃ vector

Use the de Rham complexes of the two factors. The applied product-star
rule is ⋆(α_p∧β_q)=(-1)^((4-p)q)⋆₄α_p∧⋆₇β_q. On radius-R S⁷ the
2-form star scales by R³ and the 3-form star by R. Computing d⋆ of the
field strength gives three different (external, internal) degrees.
We keep all three; the massive four-dimensional Proca equation actually
implies its missing divergence constraint, it is not imposed by hand.
The internal input is a nonzero coclosed eigenmode of δd; no mass for
the four-dimensional vector is presumed. -/
noncomputable section
namespace AdS4CFT3.D4FluxThreeFormVectorMaxwell
open D4FluxThreeFormVectorGauge
open scoped TensorProduct
variable {H I:ℕ→Type*} [∀p,AddCommGroup (H p)] [∀p,Module ℝ (H p)]
  [∀p,AddCommGroup (I p)] [∀p,Module ℝ (I p)]
structure Four (H:ℕ→Type*) [∀p,AddCommGroup (H p)] [∀p,Module ℝ (H p)] extends Exterior H where
  star₁:H 1≃ₗ[ℝ]H 3
  star₂:H 2≃ₗ[ℝ]H 2
structure Seven (I:ℕ→Type*) [∀p,AddCommGroup (I p)] [∀p,Module ℝ (I p)] extends Exterior I where
  star₂:I 2≃ₗ[ℝ]I 5
  star₃:I 3≃ₗ[ℝ]I 4
/-- The codifferential in seven Euclidean dimensions has minus sign on
three-forms. The resulting operator acts on coclosed two-forms. -/
def angular (K:Seven I) (y:I 2):I 2:=
  -K.star₂.symm (K.d 4 (K.star₃ (K.d 2 y)))
def Coclosed (K:Seven I) (y:I 2):Prop:=K.d 5 (K.star₂ y)=0
theorem star_eigen (K:Seven I) (y:I 2) (e:ℝ):
    angular K y=e • y ↔ K.d 4 (K.star₃ (K.d 2 y))=(-e) • K.star₂ y := by
  constructor
  · intro h;have T:=congrArg K.star₂ h
    simp only [angular,map_neg,map_smul,LinearEquiv.apply_symm_apply] at T
    rw [neg_smul,←T,neg_neg]
  · intro h;simp [angular,h]
theorem derivative_ne (K:Seven I) (y:I 2) (e:ℝ)
    (Y:y≠0) (E:e≠0) (eig:angular K y=e • y):K.d 2 y≠0 := by
  intro u;have z:e • y=0:=by rw [←eig];simp [angular,u]
  exact (smul_eq_zero.mp z).elim E Y
/-- Nonzero eigenvalue also excludes any similarity to an exact dZ
which could have been removed by another internal gauge choice. -/
theorem not_exact (K:Seven I) (y:I 2) (e:ℝ) (Y:y≠0) (E:e≠0)
    (eig:angular K y=e • y):y∉LinearMap.range (K.d 1) := by
  rintro ⟨v,rfl⟩;exact derivative_ne K _ _ Y E eig (K.squares 1 v)
def kinetic (D:Four H) (B:H 1):H 3:=D.d 2 (D.star₂ (D.d 1 B))
def proca (D:Four H) (R e:ℝ) (B:H 1):H 3:=kinetic D B+(e/R^2) • (D.star₁ B)
def Lorenz (D:Four H) (B:H 1):Prop:=D.d 3 (D.star₁ B)=0
theorem divergence (D:Four H) {R e:ℝ} (NR:R≠0) (NE:e≠0) (B:H 1)
    (P:proca D R e B=0):Lorenz D B := by
  have eq:=congrArg (D.d 3) P
  simp only [proca,kinetic,map_add,map_smul,D.squares,zero_add,map_zero] at eq
  exact (smul_eq_zero.mp eq).resolve_left (div_ne_zero NE (pow_ne_zero _ NR))
/-- The actual three product-tensor components of d⋆δF. A top external
background form wedges to zero with both nonzero components of δF. -/
def residual (D:Four H) (K:Seven I) (R:ℝ) (B:H 1) (y:I 2):
    ((H 2)⊗[ℝ](I 6))×((H 3)⊗[ℝ](I 5))×((H 4)⊗[ℝ](I 4)):=
  ((D.star₂ (D.d 1 B)) ⊗ₜ[ℝ] (K.d 5 ((R^3) • K.star₂ y)),
    (kinetic D B) ⊗ₜ[ℝ] ((R^3) • K.star₂ y) -
      (D.star₁ B) ⊗ₜ[ℝ] (K.d 4 (R • K.star₃ (K.d 2 y))),
    (D.d 3 (D.star₁ B)) ⊗ₜ[ℝ] (R • K.star₃ (K.d 2 y)))
theorem horizontal (D:Four H) (K:Seven I) (R:ℝ) (B:H 1) (y:I 2)
    (C:Coclosed K y):(residual D K R B y).1=0:=by
  simp [residual,Coclosed] at C ⊢;rw [C];simp
theorem mass_equation (D:Four H) (K:Seven I) (R e:ℝ) (NR:R≠0)
    (B:H 1) (y:I 2) (eig:angular K y=e • y):
    (residual D K R B y).2.1= (R^3) • ((proca D R e B) ⊗ₜ[ℝ] K.star₂ y) := by
  have f:R^3*(e/R^2)=R*e:=by field_simp [NR] <;>ring
  simp only [residual,Prod.snd,Prod.fst,map_smul,(star_eigen _ _ _).mp eig,
    TensorProduct.tmul_smul,smul_smul,proca,TensorProduct.add_tmul,smul_add,
    ←TensorProduct.smul_tmul',f]
  module
theorem subsidiary (D:Four H) (K:Seven I) (R:ℝ) (B:H 1) (y:I 2) (L:Lorenz D B):
    (residual D K R B y).2.2=0 := by
  change (D.d 3 (D.star₁ B)) ⊗ₜ[ℝ] (R • K.star₃ (K.d 2 y))=0
  rw [show D.d 3 (D.star₁ B)=0 from L];simp
/-- Equivalence for the *undivided eleven-dimensional tensor residual*.
Pure tensor cancellation is justified by a nonzero angular vector; no
radial norm or four-dimensional field amplitude is divided out. -/
theorem original_iff_Proca (D:Four H) (K:Seven I) (R e:ℝ) (NR:R≠0) (NE:e≠0)
    (B:H 1) (y:I 2) (Y:y≠0) (C:Coclosed K y) (eig:angular K y=e • y):
    residual D K R B y=0 ↔ proca D R e B=0 := by
  constructor
  · intro h;have u:(residual D K R B y).2.1=0:=congrArg (fun p=>p.2.1) h
    rw [mass_equation D K R e NR B y eig] at u
    have n: K.star₂ y ≠0 :=fun t=>Y (K.star₂.map_eq_zero_iff.mp t)
    exact (pure_zero _ n).mp ((smul_eq_zero.mp u).resolve_left (pow_ne_zero _ NR))
  · intro h
    apply Prod.ext
    · exact horizontal D K R B y C
    · apply Prod.ext
      · change (residual D K R B y).2.1=0;rw [mass_equation D K R e NR B y eig,h];simp
      · exact subsidiary D K R B y (divergence D NR NE B h)
theorem gauge_iff (D:Four H) (K:Seven I) (R e:ℝ) (NR:R≠0) (NE:e≠0)
    (A:Potential H) (y:I 2) (Y:y≠0) (C:Coclosed K y) (eig:angular K y=e • y):
    residual D K R (invariant D.toExterior A) y=0 ↔
      proca D R e (invariant D.toExterior A)=0:=
  original_iff_Proca D K R e NR NE _ y Y C eig
end AdS4CFT3.D4FluxThreeFormVectorMaxwell
#print axioms AdS4CFT3.D4FluxThreeFormVectorMaxwell.original_iff_Proca
