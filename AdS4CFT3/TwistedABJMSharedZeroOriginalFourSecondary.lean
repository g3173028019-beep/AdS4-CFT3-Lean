import AdS4CFT3.TwistedABJMSharedZeroOriginalCommonRows
import AdS4CFT3.TwistedABJMOrientedNormalizedDefect
/-! # The true four secondary rows of a shared-zero overlap
The two secondary zero defects each have two accompanying
pole defects. The first square uses the original flavor
orientation; the second shares the same numerator flavor but
exchanges the two denominator labels. The verified exact
same-doublet permutation invariance allows the four original
secondary row identities to be taken from the existing
true square row charts, including their actual regular exterior
edge factors. Together with the two common original rows this
gives the complete six-row exact shared-zero normalization. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset
namespace SharedZeroOverlapLabels
variable (O:SharedZeroOverlapLabels)

def secondSquare:AlternatingSquareLabels 3 where
  x:=O.L.x
  y:=O.e
  u:=O.L.u
  v:=O.f
  lowerDistinct:=by
    have H:O.e∈(univ\{O.L.x,O.L.y}:Finset (Fin 3)):=by rw [O.lowerComplement];simp
    intro E;apply (mem_sdiff.mp H).2;simp [E]
  upperDistinct:=by
    have H:O.f∈(univ\{O.L.u,O.L.v}:Finset (Fin 3)):=by rw [O.upperComplement];simp
    intro E;apply (mem_sdiff.mp H).2;simp [E]

def secondaryZero1(Y:Flavors)(x y:Fin 3→ℂ):ℂ:=O.L.c Y x y
def secondaryZero2(Y:Flavors)(x y:Fin 3→ℂ):ℂ:=letterDefect Y (y O.f/x O.e) 3
def secondaryLowerB1(k:ℕ)(Y:Flavors)(x y:Fin 3→ℂ):ℂ:=O.L.lowerB k Y x y
def secondaryUpperD1(k:ℕ)(τ:ℂ)(Y:Flavors)(x y:Fin 3→ℂ):ℂ:=O.L.upperD k τ Y x y
def secondaryLowerB2(k:ℕ)(Y:Flavors)(x y:Fin 3→ℂ):ℂ:=
  O.secondSquare.lowerB k (orientDoublets Y true false) x y
def secondaryUpperD2(k:ℕ)(τ:ℂ)(Y:Flavors)(x y:Fin 3→ℂ):ℂ:=
  O.secondSquare.upperD k τ (orientDoublets Y true false) x y

theorem second_square_b_defect_transport(Y:Flavors)(x y:Fin 3→ℂ):
    O.secondSquare.b (orientDoublets Y true false) x y=O.upperPole2 Y x y:=by
  change letterDefect (orientDoublets Y true false) (y O.L.u/x O.e) 0=letterDefect Y (y O.L.u/x O.e) 1
  rw [denominator_exchange_letter_defect] <;> rfl

theorem second_square_d_defect_transport(Y:Flavors)(x y:Fin 3→ℂ):
    O.secondSquare.d (orientDoublets Y true false) x y=O.lowerPole2 Y x y:=by
  change letterDefect (orientDoublets Y true false) (y O.f/x O.L.x) 1=letterDefect Y (y O.f/x O.L.x) 0
  rw [denominator_exchange_letter_defect] <;> rfl

theorem second_square_c_defect_transport(Y:Flavors)(x y:Fin 3→ℂ):
    O.secondSquare.c (orientDoublets Y true false) x y=O.secondaryZero2 Y x y:=by
  change letterDefect (orientDoublets Y true false) (y O.f/x O.e) 3=letterDefect Y (y O.f/x O.e) 3
  rw [denominator_exchange_letter_defect] <;> rfl

theorem actual_secondary_defect_relations {k:ℕ}{τ:ℂ}{Y:Flavors}{x y:Fin 3→ℂ}
    (ny:∀a,Y a≠0)(R:configurationRegular Y x y)(S:solutions k τ Y x y):
    O.upperPole1 Y x y=O.secondaryLowerB1 k Y x y*O.secondaryZero1 Y x y∧
    O.lowerPole1 Y x y=O.secondaryUpperD1 k τ Y x y*O.secondaryZero1 Y x y∧
    O.upperPole2 Y x y=O.secondaryLowerB2 k Y x y*O.secondaryZero2 Y x y∧
    O.lowerPole2 Y x y=O.secondaryUpperD2 k τ Y x y*O.secondaryZero2 Y x y:=by
  let Y':=orientDoublets Y true false
  have ny':∀a,Y' a≠0:=orientDoublets_nonzero ny true false
  have R':configurationRegular Y' x y:=(orientDoublets_original_regular Y true false x y).mpr R
  have S':solutions k τ Y' x y:=(orientDoublets_original_solutions k τ Y true false x y).mpr S
  have B2:=O.secondSquare.genuine_lowerB_relation ny' R' S'
  have D2:=O.secondSquare.genuine_upperD_relation ny' R' S'
  have H1:O.upperPole1 Y x y=O.secondaryLowerB1 k Y x y*O.secondaryZero1 Y x y:=O.L.genuine_lowerB_relation ny R S
  have H2:O.lowerPole1 Y x y=O.secondaryUpperD1 k τ Y x y*O.secondaryZero1 Y x y:=O.L.genuine_upperD_relation ny R S
  change O.secondSquare.b (orientDoublets Y true false) x y=O.secondaryLowerB2 k Y x y*O.secondSquare.c (orientDoublets Y true false) x y at B2
  change O.secondSquare.d (orientDoublets Y true false) x y=O.secondaryUpperD2 k τ Y x y*O.secondSquare.c (orientDoublets Y true false) x y at D2
  rw [O.second_square_b_defect_transport,O.second_square_c_defect_transport] at B2
  rw [O.second_square_d_defect_transport,O.second_square_c_defect_transport] at D2
  exact ⟨H1,H2,B2,D2⟩


#print axioms actual_secondary_defect_relations
end SharedZeroOverlapLabels
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
