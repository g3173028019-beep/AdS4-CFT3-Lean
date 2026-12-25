import AdS4CFT3.TwistedABJMPrincipalDivisorSeparation
/-! # Exact same-chirality flavor reorientation
The two numerator and two denominator chemical labels may be
independently exchanged without changing any original matter
ratio, physical divisor regularity, or Bethe equation. The same
permutation of the positive principal chemical angles preserves
their sum and commutes with physical exponentiation. This
allows the actual orientation of a four-flavor collision cycle
to be aligned with the fixed normalized square charts. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

def orientDoublets {A:Type*}(f:Fin 4→A)(l u:Bool):Fin 4→A:=
  ![if l then f 1 else f 0,if l then f 0 else f 1,
    if u then f 3 else f 2,if u then f 2 else f 3]

theorem orientDoublets_phase(θ:Angles)(l u:Bool):
    phaseFugacity (orientDoublets θ l u)=orientDoublets (phaseFugacity θ) l u:=by
  cases l <;> cases u <;> funext a <;>fin_cases a <;>
    simp [orientDoublets,phaseFugacity]

theorem orientDoublets_principal {θ:Angles}(P:principalAngles θ)(l u:Bool):
    principalAngles (orientDoublets θ l u):=by
  constructor
  · intro a
    cases l <;> cases u <;>fin_cases a <;>simp [orientDoublets,P.1]
  · have S:=P.2
    rw [Fin.sum_univ_four] at S ⊢
    cases l <;> cases u <;>simp [orientDoublets] <;>linarith

theorem orientDoublets_matter(Y:Flavors)(l u:Bool)(r:ℂ):
    matter (orientDoublets Y l u) r=matter Y r:=by
  cases l <;>cases u <;>simp [orientDoublets,matter,numerator,denominator,mul_comm]

theorem orientDoublets_edge_regular(Y:Flavors)(l u:Bool)(x y:ℂ):
    regularEdge (orientDoublets Y l u) x y↔regularEdge Y x y:=by
  cases l <;>cases u <;>simp [orientDoublets,regularEdge,edgeNum,edgeDen,mul_comm]

theorem orientDoublets_regular(Y:Flavors)(l u:Bool)(r:ℂ):
    regular (orientDoublets Y l u) r↔regular Y r:=by
  cases l <;>cases u <;>simp [orientDoublets,regular,numerator,denominator,mul_comm]

theorem orientDoublets_original_solutions {J:Type*}[Fintype J]
    (k:ℕ)(τ:ℂ)(Y:Flavors)(l u:Bool)(x y:J→ℂ):
    solutions k τ (orientDoublets Y l u) x y↔solutions k τ Y x y:=by
  simp only [solutions,lowRow,highRow,orientDoublets_matter]

theorem orientDoublets_original_regular {J:Type*}[Fintype J]
    (Y:Flavors)(l u:Bool)(x y:J→ℂ):
    configurationRegular (orientDoublets Y l u) x y↔configurationRegular Y x y:=by
  simp only [configurationRegular,orientDoublets_regular]

theorem orientDoublets_balanced {Y:Flavors}(B:balanced Y)(l u:Bool):
    balanced (orientDoublets Y l u):=by
  unfold balanced at B ⊢
  rw [Fin.prod_univ_four] at B ⊢
  cases l <;>cases u <;>simp [orientDoublets,mul_comm,mul_left_comm,mul_assoc] at B ⊢ <;>exact B

#print axioms orientDoublets_original_solutions
#print axioms orientDoublets_balanced
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
