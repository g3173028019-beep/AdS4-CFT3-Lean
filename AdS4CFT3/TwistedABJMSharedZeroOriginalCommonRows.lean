import AdS4CFT3.TwistedABJMRankThreeOverlappingSquares
import AdS4CFT3.TwistedABJMSharedZeroOverlapLoopAlgebra
/-! # The true two common-defect rows of the seven-edge shared-zero overlap
For an oriented rank-three overlap sharing the zero of flavor 2,
the common lower row has that numerator defect and two actual
denominator defects (flavors 1 and 0). The common upper row
contains the same numerator defect and two actual denominator
defects (flavors 0 and 1). There are exactly three opposite
labels in each row. The exact original Bethe equations therefore
give a=A d_b d_f=C b_y b_e with A,C the inverses of the
actual Chern-Simons powers times three regular-residue products.
This supplies the actual shared-defect identities required by
the two-loop scalar algebra. The four secondary row relations
and overlap limit/handle analysis are separate next steps. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Complex

theorem inverse_common_zero_row {s a p q r d₁ d₂:ℂ}
    (n₁:d₁≠0)(n₂:d₂≠0)(E:s*((a*p)*(q/d₁)*(r/d₂))=1):
    a=(s*p*q*r)⁻¹*d₁*d₂:=by
  have H:(s*p*q*r)*a=d₁*d₂:=by
    field_simp [n₁,n₂] at E
    linear_combination E
  have nc:s*p*q*r≠0:=by intro h;rw [h,zero_mul] at H;exact (mul_ne_zero n₁ n₂) H.symm
  have E':=congrArg (fun v=>(s*p*q*r)⁻¹*v) H
  rw [←mul_assoc,inv_mul_cancel₀ nc,one_mul] at E'
  simpa only [mul_assoc] using E'

structure SharedZeroOverlapLabels where
  L:AlternatingSquareLabels 3
  e:Fin 3
  f:Fin 3
  lowerComplement:(univ\{L.x,L.y}:Finset (Fin 3))={e}
  upperComplement:(univ\{L.u,L.v}:Finset (Fin 3))={f}

namespace SharedZeroOverlapLabels
variable (O:SharedZeroOverlapLabels)

def commonZero(Y:Flavors)(x y:Fin 3→ℂ):ℂ:=letterDefect Y (y O.L.u/x O.L.x) 2
def lowerPole1(Y:Flavors)(x y:Fin 3→ℂ):ℂ:=letterDefect Y (y O.L.v/x O.L.x) 1
def lowerPole2(Y:Flavors)(x y:Fin 3→ℂ):ℂ:=letterDefect Y (y O.f/x O.L.x) 0
def upperPole1(Y:Flavors)(x y:Fin 3→ℂ):ℂ:=letterDefect Y (y O.L.u/x O.L.y) 0
def upperPole2(Y:Flavors)(x y:Fin 3→ℂ):ℂ:=letterDefect Y (y O.L.u/x O.e) 1

def commonLowerCoefficient(k:ℕ)(Y:Flavors)(x y:Fin 3→ℂ):ℂ:=
  ((x O.L.x)^k*squareResidueA Y (y O.L.u/x O.L.x)*
    squareResidueD Y (y O.L.v/x O.L.x)*squareResidueC Y (y O.f/x O.L.x))⁻¹
def commonUpperCoefficient(k:ℕ)(τ:ℂ)(Y:Flavors)(x y:Fin 3→ℂ):ℂ:=
  (τ*(y O.L.u)^k*squareResidueA Y (y O.L.u/x O.L.x)*
    squareResidueC Y (y O.L.u/x O.L.y)*squareResidueD Y (y O.L.u/x O.e))⁻¹

theorem actual_common_lower_defect_product {k:ℕ}{τ:ℂ}{Y:Flavors}{x y:Fin 3→ℂ}
    (ny:∀a,Y a≠0)(R:configurationRegular Y x y)(S:solutions k τ Y x y):
    O.commonZero Y x y=O.commonLowerCoefficient k Y x y*O.lowerPole1 Y x y*O.lowerPole2 Y x y:=by
  have E:=S.1 O.L.x
  rw [lowRow,rank_three_product_split _ O.L.upperDistinct O.upperComplement,
    genuine_square_zeroA_factor Y _ _ ny,genuine_square_poleD_factor Y _ _ ny,
    genuine_square_poleC_factor Y _ _ ny] at E
  exact inverse_common_zero_row (regular_letter_defect_nonzero _ _ ny (R.2.2 O.L.x O.L.v) 1)
    (regular_letter_defect_nonzero _ _ ny (R.2.2 O.L.x O.f) 0) E

theorem actual_common_upper_defect_product {k:ℕ}{τ:ℂ}{Y:Flavors}{x y:Fin 3→ℂ}
    (ny:∀a,Y a≠0)(R:configurationRegular Y x y)(S:solutions k τ Y x y):
    O.commonZero Y x y=O.commonUpperCoefficient k τ Y x y*O.upperPole1 Y x y*O.upperPole2 Y x y:=by
  have E:=S.2 O.L.u
  rw [highRow,rank_three_product_split _ O.L.lowerDistinct O.lowerComplement,
    genuine_square_zeroA_factor Y _ _ ny,genuine_square_poleC_factor Y _ _ ny,
    genuine_square_poleD_factor Y _ _ ny] at E
  have H: (τ*(y O.L.u)^k)*((O.commonZero Y x y*squareResidueA Y (y O.L.u/x O.L.x))*
      (squareResidueC Y (y O.L.u/x O.L.y)/O.upperPole1 Y x y)*
      (squareResidueD Y (y O.L.u/x O.e)/O.upperPole2 Y x y))=1:=by
    rw [mul_assoc];exact E
  exact inverse_common_zero_row (regular_letter_defect_nonzero _ _ ny (R.2.2 O.L.y O.L.u) 0)
    (regular_letter_defect_nonzero _ _ ny (R.2.2 O.e O.L.u) 1) H

#print axioms actual_common_lower_defect_product
#print axioms actual_common_upper_defect_product
end SharedZeroOverlapLabels
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
