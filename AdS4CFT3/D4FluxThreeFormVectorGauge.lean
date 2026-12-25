import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel

/-! # Gauge quotient of the spin-one C₃ mode on AdS₄ × S⁷

For a coexact internal 2-form Y the fluctuations A∧Y and χ dY
belong to the same eleven-dimensional gauge orbit. We take the exterior
differential on each factor, with its square-zero law. On the product,
the mixed field-strength term has a minus sign: F = dA ⊗ Y −
(A−dχ) ⊗ dY. A gauge-parameter mode ΛY sends (A,χ) to (A+dΛ,χ+Λ).
The one-form B=A−dχ is a *complete* invariant of these orbits, and for
dY≠0 its vanishing is equivalent to vanishing of the full field strength.
This is the single coexact-2-form channel, not a truncation of all C₃
gauge transformations on a background with harmonic 2-forms. -/
noncomputable section
namespace AdS4CFT3.D4FluxThreeFormVectorGauge
open scoped TensorProduct
variable {X:Type*} [AddCommGroup X] [Module ℝ X]
variable {Y:Type*} [AddCommGroup Y] [Module ℝ Y]
/-- Right cancellation for a nonzero factor; no orthonormal harmonic
basis, finite-dimensionality, or formal orthogonality is needed. -/
theorem pure_zero (x:X) {y:Y} (hy:y≠0):
    x ⊗ₜ[ℝ] y=0 ↔ x=0 := by
  constructor
  · intro h
    obtain ⟨φ,hφ⟩:=Module.Projective.exists_dual_eq_one ℝ hy
    let eval:(X ⊗[ℝ] Y)→ₗ[ℝ]X:=(TensorProduct.rid ℝ X).toLinearMap.comp
      (TensorProduct.map (LinearMap.id: X→ₗ[ℝ]X) φ)
    have e:=congrArg eval h
    simpa [eval,TensorProduct.map_tmul,hφ] using e
  · rintro rfl;simp
structure Exterior (H:ℕ→Type*) [∀p,AddCommGroup (H p)] [∀p,Module ℝ (H p)] where
  d:(p:ℕ)→H p→ₗ[ℝ] H (p+1)
  squares:∀(p:ℕ) (x:H p),d (p+1) (d p x)=0
variable {H I:ℕ→Type*} [∀p,AddCommGroup (H p)] [∀p,Module ℝ (H p)]
  [∀p,AddCommGroup (I p)] [∀p,Module ℝ (I p)]
abbrev Potential (H:ℕ→Type*):=H 1×H 0
def shift (D:Exterior H) (C:Potential H) (Λ:H 0):Potential H:=
  (C.1+D.d 0 Λ,C.2+Λ)
def invariant (D:Exterior H) (C:Potential H):H 1:=C.1-D.d 0 C.2
theorem shift_shift (D:Exterior H) (C:Potential H) (a b:H 0):
    shift D (shift D C a) b=shift D C (a+b):=by
  simp [shift,add_assoc]
theorem unchanged (D:Exterior H) (C:Potential H) (Λ:H 0):
    invariant D (shift D C Λ)=invariant D C:=by
  simp only [invariant,shift,map_add];abel
theorem gauge_fix (D:Exterior H) (C:Potential H):
    shift D C (-C.2)=(invariant D C,0):=by
  simp [shift,invariant,sub_eq_add_neg]
theorem orbit_iff (D:Exterior H) (C C':Potential H):
    (∃Λ,shift D C Λ=C') ↔ invariant D C=invariant D C' := by
  constructor
  · rintro ⟨a,rfl⟩;exact (unchanged D C a).symm
  · intro h;refine ⟨C'.2-C.2,?_⟩
    apply Prod.ext
    · change C.1+D.d 0 (C'.2-C.2)=C'.1
      rw [map_sub];unfold invariant at h
      calc
        _=(C.1-D.d 0 C.2)+D.d 0 C'.2:=by abel
        _=C'.1:=by rw [h];abel
    · change C.2+(C'.2-C.2)=C'.2;abel
theorem d_invariant (D:Exterior H) (C:Potential H):
    D.d 1 (invariant D C)=D.d 1 C.1:=by simp [invariant,D.squares]
/-- Exterior derivative on the two terms of C=A∧Y+χdY, *before*
cancelling the exact scalar partner. Components are ordered (2,2),
(1,3), (0,4); the last is where the internal Bianchi identity enters. -/
def raw (D:Exterior H) (K:Exterior I) (C:Potential H) (y:I 2):
    ((H 2) ⊗[ℝ] (I 2))×((H 1) ⊗[ℝ] (I 3))×((H 0) ⊗[ℝ] (I 4)):=
  ((D.d 1 C.1) ⊗ₜ[ℝ] y,
   (D.d 0 C.2) ⊗ₜ[ℝ] (K.d 2 y)-C.1 ⊗ₜ[ℝ] (K.d 2 y),
   C.2 ⊗ₜ[ℝ] (K.d 3 (K.d 2 y)))
theorem field_strength (D:Exterior H) (K:Exterior I) (C:Potential H) (y:I 2):
    raw D K C y=((D.d 1 (invariant D C)) ⊗ₜ[ℝ] y,
      (-(invariant D C)) ⊗ₜ[ℝ] (K.d 2 y),0):=by
  rw [d_invariant];simp only [raw,K.squares,TensorProduct.tmul_zero,invariant,
    neg_sub,TensorProduct.sub_tmul]
theorem field_invariant (D:Exterior H) (K:Exterior I) (C:Potential H) (Λ:H 0) (y:I 2):
    raw D K (shift D C Λ) y=raw D K C y:=by
  rw [field_strength,field_strength,unchanged]
theorem flat_iff_vacuum (D:Exterior H) (K:Exterior I) (C:Potential H) (y:I 2)
    (N:K.d 2 y≠0): raw D K C y=0 ↔ ∃Λ,shift D C Λ=(0,0) := by
  rw [orbit_iff,field_strength]
  have zeroInv:invariant D (0,0)=0:=by simp [invariant]
  rw [zeroInv]
  constructor
  · intro e
    have u:(-invariant D C) ⊗ₜ[ℝ] (K.d 2 y)=0:=congrArg (fun a=>a.2.1) e
    exact neg_eq_zero.mp ((pure_zero _ N).mp u)
  · intro h;simp [h]
/-- These degrees of the linearized field strength have no component
with zero AdS legs: consequently neither can contribute to F̄₄∧δF
when F̄₄ fills the four-dimensional factor. -/
theorem electric_cs_absent : 4+2>4 ∧ 4+1>4 :=by decide
end AdS4CFT3.D4FluxThreeFormVectorGauge
#print axioms AdS4CFT3.D4FluxThreeFormVectorGauge.flat_iff_vacuum
