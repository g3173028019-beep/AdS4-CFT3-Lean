import AdS4CFT3.TwistedABJMSharedZeroOriginalFourSecondary
/-! # Exact shared-zero closed overlap loop from original six rows
Combine the verified actual common-defect rows and the exact
secondary four rows with the original superpotential normalized
loop at each square. The result applies at any regular original
rank-three point, while its use in a finite singular limit
requires continuity of the genuine remaining residue factors. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset
namespace SharedZeroOverlapLabels
variable (O:SharedZeroOverlapLabels)

theorem actual_shared_zero_two_loop_relations {Y:Flavors}{x y:Fin 3→ℂ}
    (ny:∀a,Y a≠0)(B:balanced Y)(R:configurationRegular Y x y):
    (1-O.commonZero Y x y)*(1-O.secondaryZero1 Y x y)=
      (1-O.upperPole1 Y x y)*(1-O.lowerPole1 Y x y)∧
    (1-O.commonZero Y x y)*(1-O.secondaryZero2 Y x y)=
      (1-O.upperPole2 Y x y)*(1-O.lowerPole2 Y x y):=by
  let Y':=orientDoublets Y true false
  have ny':∀a,Y' a≠0:=orientDoublets_nonzero ny true false
  have B':balanced Y':=orientDoublets_balanced B true false
  have L1:=genuine_balanced_square_loop Y (x O.L.x) (x O.L.y) (y O.L.u) (y O.L.v)
    ny B (R.1 O.L.x) (R.1 O.L.y)
  have L2:=genuine_balanced_square_loop Y' (x O.L.x) (x O.e) (y O.L.u) (y O.f)
    ny' B' (R.1 O.L.x) (R.1 O.e)
  have A:O.secondSquare.a (orientDoublets Y true false) x y=O.commonZero Y x y:=by
    change letterDefect (orientDoublets Y true false) (y O.L.u/x O.L.x) 2=letterDefect Y (y O.L.u/x O.L.x) 2
    rw [denominator_exchange_letter_defect]
    rfl
  change (1-O.secondSquare.a (orientDoublets Y true false) x y)*
    (1-O.secondSquare.c (orientDoublets Y true false) x y)=
    (1-O.secondSquare.b (orientDoublets Y true false) x y)*
      (1-O.secondSquare.d (orientDoublets Y true false) x y) at L2
  rw [A,O.second_square_b_defect_transport,O.second_square_d_defect_transport,O.second_square_c_defect_transport] at L2
  exact ⟨L1,L2⟩

theorem actual_shared_zero_six_row_loop_constraints {k:ℕ}{τ:ℂ}{Y:Flavors}{x y:Fin 3→ℂ}
    (ny:∀a,Y a≠0)(B:balanced Y)(R:configurationRegular Y x y)(S:solutions k τ Y x y):
    let a:=O.commonZero Y x y
    let c1:=O.secondaryZero1 Y x y
    let c2:=O.secondaryZero2 Y x y
    let A:=O.commonLowerCoefficient k Y x y
    let C:=O.commonUpperCoefficient k τ Y x y
    let B1:=O.secondaryLowerB1 k Y x y
    let B2:=O.secondaryLowerB2 k Y x y
    let D1:=O.secondaryUpperD1 k τ Y x y
    let D2:=O.secondaryUpperD2 k τ Y x y
    A*D1*D2=C*B1*B2∧B1+D1=1+A*D1*D2*c2-a+B1*D1*c1∧
      B2+D2=1+A*D1*D2*c1-a+B2*D2*c2:=by
  obtain ⟨B1,D1,B2,D2⟩:=O.actual_secondary_defect_relations ny R S
  obtain ⟨L1,L2⟩:=O.actual_shared_zero_two_loop_relations ny B R
  exact shared_zero_overlap_loop_algebra
    (regular_letter_defect_nonzero _ _ ny (R.2.2 O.L.y O.L.v) 3)
    (regular_letter_defect_nonzero _ _ ny (R.2.2 O.e O.f) 3)
    (O.actual_common_lower_defect_product ny R S) (O.actual_common_upper_defect_product ny R S)
    B1 B2 D1 D2 L1 L2

#print axioms actual_shared_zero_six_row_loop_constraints
end SharedZeroOverlapLabels
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
