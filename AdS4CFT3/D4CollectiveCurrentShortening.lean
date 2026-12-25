import AdS4CFT3.D4CollectiveSymmetricMultiplicity
import Mathlib.LinearAlgebra.Dimension.Finite

/-! # Momentum-space divergence nulls for the candidate current multiplet

Use complex 3D momenta p₊, p₀, p₋, weights 2,0,-2. A singly
conserved spin-j conformal primary has a first null of spin j−1
at one additional translation. In the differential-symbol algebra
the relations are multiplication by p₊s²+2p₀st+p₋t² on spin
polarizations. We implement this for j=1 and 3/2, prove injection
at every momentum degree, and compute *quotient* dimensions. It
is an explicitly stated conformal-multiplet input that these are the
only null modules of the conserved current; the rank calculation
itself does not assume independent divergence equations. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveCurrentShortening
open MvPolynomial
abbrev I := Fin 3
abbrev P := MvPolynomial I ℂ
abbrev H (d : ℕ) := homogeneousSubmodule I ℂ d
def multiplicity (d : ℕ) := (d+2).choose 2

theorem momentum (d : ℕ) : Module.finrank ℂ (H d)=multiplicity d :=
  D4CollectiveSymmetricMultiplicity.polynomial_rank 2 d

local instance hfinite (d : ℕ) : Module.Finite ℂ (H d) := Module.finite_of_finrank_pos (by
  rw [momentum]; exact Nat.choose_pos (by omega))

def coord (d : ℕ) (i : I) : H d →ₗ[ℂ] H (d+1) where
  toFun p:=⟨X i*p.1,by rw [mul_comm];exact p.2.mul (isHomogeneous_X ℂ i)⟩
  map_add' p q:=Subtype.ext (mul_add _ _ _)
  map_smul' c p:=Subtype.ext (mul_smul_comm _ _ _)

theorem coord_injective (d : ℕ) (i : I) : Function.Injective (coord d i) := by
  intro p q e
  apply Subtype.ext; exact mul_left_cancel₀ (X_ne_zero i) (congrArg Subtype.val e)

def vectorNull (d : ℕ) : H d →ₗ[ℂ] (Fin 3→H (d+1)) :=
  LinearMap.pi ![coord d 0,(2:ℂ) • coord d 1,coord d 2]

def spinorNull (d : ℕ) : (Fin 2→H d) →ₗ[ℂ] (Fin 4→H (d+1)) := by
  let a : (Fin 2→H d) →ₗ[ℂ] H d := LinearMap.proj 0
  let b : (Fin 2→H d) →ₗ[ℂ] H d := LinearMap.proj 1
  exact LinearMap.pi ![(coord d 0).comp a,
    (2:ℂ) • (coord d 1).comp a+(coord d 0).comp b,
    (coord d 2).comp a+(2:ℂ) • (coord d 1).comp b,(coord d 2).comp b]

theorem vector_independent (d : ℕ) : Function.Injective (vectorNull d) := by
  intro p q h; exact coord_injective d 0 (congrFun h 0)

theorem spinor_independent (d : ℕ) : Function.Injective (spinorNull d) := by
  intro p q h; funext i;fin_cases i
  · exact coord_injective d 0 (congrFun h 0)
  · exact coord_injective d 2 (congrFun h 3)

abbrev ConservedVector (d : ℕ) := (Fin 3→H (d+1)) ⧸ LinearMap.range (vectorNull d)
abbrev ConservedSpinor (d : ℕ) := (Fin 4→H (d+1)) ⧸ LinearMap.range (spinorNull d)

theorem vector_dimensions (d : ℕ) :
    Module.finrank ℂ (ConservedVector d)+multiplicity d=3*multiplicity (d+1) := by
  have r:=(LinearMap.range (vectorNull d)).finrank_quotient_add_finrank
  rw [LinearMap.finrank_range_of_inj (vector_independent d)] at r
  simpa [Module.finrank_pi_fintype,momentum] using r

theorem spinor_dimensions (d : ℕ) :
    Module.finrank ℂ (ConservedSpinor d)+2*multiplicity d=4*multiplicity (d+1) := by
  have r:=(LinearMap.range (spinorNull d)).finrank_quotient_add_finrank
  rw [LinearMap.finrank_range_of_inj (spinor_independent d)] at r
  simpa [Module.finrank_pi_fintype,momentum] using r

theorem triangular (d : ℕ) : 2*multiplicity d=(d+1)*(d+2) := by
  have h:=Nat.ascFactorial_eq_factorial_mul_choose d 2
  simpa [multiplicity,Nat.ascFactorial,Nat.factorial,mul_comm,mul_left_comm,mul_assoc] using h.symm

/-- After d+1 derivatives conservation removes exactly one copy of
the degree-d scalar derivative module, or two for the spinor null. -/
theorem vector_closed (d : ℕ) : Module.finrank ℂ (ConservedVector d)=(d+2)*(d+4) := by
  have a:=vector_dimensions d
  have b:=triangular d; have c:=triangular (d+1)
  ring_nf at a b c ⊢;omega

theorem spinor_closed (d : ℕ) : Module.finrank ℂ (ConservedSpinor d)=(d+2)*(d+5) := by
  have a:=spinor_dimensions d
  have b:=triangular d; have c:=triangular (d+1)
  ring_nf at a b c ⊢;omega

/-- Derivative order m, including m=0 where the null has not
appeared. This convention avoids subtracting a fictitious constant
degree-minus-one mode. -/
def vector : ℕ→ℕ
  | 0=>3
  | m+1=>Module.finrank ℂ (ConservedVector m)

def spinor : ℕ→ℕ
  | 0=>4
  | m+1=>Module.finrank ℂ (ConservedSpinor m)

theorem all_vector (m : ℕ) : vector m=(m+1)*(m+3) := by
  cases m with
  | zero=>rfl
  | succ d=>rw [vector,vector_closed]

theorem all_spinor (m : ℕ) : spinor m=(m+1)*(m+4) := by
  cases m with
  | zero=>rfl
  | succ d=>rw [spinor,spinor_closed]

theorem first_nulls : vector 1=8 ∧ spinor 1=10 ∧ vector 2=15 ∧ spinor 2=18 := by
  simp [all_vector,all_spinor]

end AdS4CFT3.D4CollectiveCurrentShortening
#print axioms AdS4CFT3.D4CollectiveCurrentShortening.vector_dimensions
#print axioms AdS4CFT3.D4CollectiveCurrentShortening.all_spinor
