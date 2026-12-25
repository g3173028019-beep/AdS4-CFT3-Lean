import AdS4CFT3.TwistedABJMRankThreeLevelOneResultant
import Mathlib.Algebra.MvPolynomial.Eval
/-! # A genuine chemical polynomial for the fixed-degree square resultant
Regard the four chemical parameters as formal indeterminates
over ℂ. Both universally canceled physical square tests are
ordinary polynomials in the remaining ratio z with coefficients
in the multivariate chemical polynomial ring. The first has the
same degree-four expression before simplification by balance;
the second is already fully chemical-polynomial. Taking the
fixed (4,6) Sylvester resultant in this coefficient ring and
evaluating the four actual fugacities recovers exactly the
physical resultant on the balanced chamber. This is a finite
algebraic obstruction independent of root ordering and later
opens a route to dense generic absence by polynomial/analytic
uniqueness. -/
noncomputable section
open scoped Classical Polynomial
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Polynomial Finset
variable {R S:Type*}[CommRing R][CommRing S]

def levelOneQuarticGeneric(Y:Fin 4→R):R[X]:=
  (1-C (Y 3)*X)*(1-C (Y 0*(Y 2)^2)*X)*(C (Y 1)*X-C (Y 3))*(C ((Y 0)^2)*X-1)-
    C (Y 0*Y 1)*(X-C ((Y 3)^2))*(C (Y 0)*X-C (Y 2))*(C (Y 0)-X)*(C (Y 1)-C (Y 0*Y 2)*X)

def levelOneGenericExteriorMutualNum(Y:Fin 4→R):R:=
  Y 0*Y 1*(Y 0*Y 1-Y 2)*(Y 0*Y 1-Y 3)
def levelOneGenericExteriorMutualDen(Y:Fin 4→R):R:=
  (Y 0*(Y 0*Y 1)-1)*(Y 1*(Y 0*Y 1)-1)
def levelOneGenericAN(Y:Fin 4→R):R[X]:=C (Y 0*Y 1)*(1-C (Y 2)*X)*(1-C (Y 3)*X)
def levelOneGenericAD(Y:Fin 4→R):R[X]:=(C (Y 0)-X)*(C (Y 1)-X)
def levelOneGenericBN0(Y:Fin 4→R):R[X]:=(1-C (Y 0*(Y 2)^2)*X)*(C (Y 1)-X)
def levelOneGenericBD(Y:Fin 4→R):R[X]:=(1-C (Y 2)*X)*(C (Y 1)-C (Y 0*Y 2)*X)
def levelOneGenericCN0(Y:Fin 4→R):R[X]:=C (Y 0*Y 1)*(X-C (Y 2*Y 3))*(X-C ((Y 3)^2))
def levelOneGenericCD(Y:Fin 4→R):R[X]:=(C (Y 0)*X-C (Y 3))*(C (Y 1)*X-C (Y 3))
def levelOneSecondaryGeneric(Y:Fin 4→R):R[X]:=
  X*C (Y 0*Y 2*levelOneGenericExteriorMutualNum Y*Y 0*Y 1)*(1-C (Y 3)*X)*
    (C (Y 0)*levelOneGenericCN0 Y*levelOneGenericBD Y-levelOneGenericBN0 Y*levelOneGenericCD Y)*
    C (Y 0-Y 1)-
    C (Y 0*Y 1*(Y 2-Y 3)*levelOneGenericExteriorMutualDen Y)*(C (Y 1)-C (Y 0*Y 2)*X)*
      (C (Y 0*Y 2)*levelOneGenericAN Y*levelOneGenericCD Y-
        C (Y 0)*levelOneGenericCN0 Y*levelOneGenericAD Y)

theorem levelOneQuarticGeneric_map (φ:R→+*S)(Y:Fin 4→R):
    (levelOneQuarticGeneric Y).map φ=levelOneQuarticGeneric (φ∘Y):=by
  simp [levelOneQuarticGeneric,Function.comp_apply]

theorem levelOneSecondaryGeneric_map (φ:R→+*S)(Y:Fin 4→R):
    (levelOneSecondaryGeneric Y).map φ=levelOneSecondaryGeneric (φ∘Y):=by
  simp [levelOneSecondaryGeneric,levelOneGenericExteriorMutualNum,levelOneGenericExteriorMutualDen,
    levelOneGenericAN,levelOneGenericAD,levelOneGenericBN0,levelOneGenericBD,levelOneGenericCN0,
    levelOneGenericCD,Function.comp_apply]

theorem levelOneQuarticGeneric_physical {Y:Flavors}(B:balanced Y):
    levelOneQuarticGeneric Y=levelOneSquareActualQuarticPolynomial Y:=by
  apply Polynomial.funext
  intro z
  rw [level_one_square_actual_quartic_eval B]
  simp only [levelOneQuarticGeneric,levelOneSquareQuartic,eval_mul,eval_sub,eval_pow,eval_C,eval_X,eval_one]
theorem levelOneSecondaryGeneric_physical(Y:Flavors):
    levelOneSecondaryGeneric Y=levelOneSquareActualSecondaryPolynomial Y:=by
  apply Polynomial.funext
  intro z
  rw [level_one_square_actual_secondary_eval]
  unfold levelOneSecondaryGeneric levelOneSquareJointSecondary levelOneGenericExteriorMutualNum
    levelOneSquareExteriorMutualNum squareHomNum edgeNum levelOneGenericExteriorMutualDen
    levelOneSquareExteriorMutualDen edgeDen levelOneGenericAN levelOneGenericAD levelOneGenericBN0
    levelOneGenericBD levelOneGenericCN0 levelOneGenericCD levelOneSquareAN levelOneSquareAD
    levelOneSquareBN0 levelOneSquareBD levelOneSquareCN0 levelOneSquareCD
  simp only [eval_mul,eval_sub,eval_C,eval_X,eval_one]
  ring

def levelOneChemicalResultant:MvPolynomial (Fin 4) ℂ:=
  (levelOneQuarticGeneric MvPolynomial.X).resultant
    (levelOneSecondaryGeneric MvPolynomial.X) 4 6

theorem level_one_chemical_resultant_eval {Y:Flavors}(B:balanced Y):
    MvPolynomial.eval Y levelOneChemicalResultant=levelOneSquareResultant Y:=by
  let φ:MvPolynomial (Fin 4) ℂ→+*ℂ:=MvPolynomial.eval Y
  change φ levelOneChemicalResultant=_
  unfold levelOneChemicalResultant
  rw [←Polynomial.resultant_map_map,levelOneQuarticGeneric_map,levelOneSecondaryGeneric_map]
  have E:φ∘MvPolynomial.X=Y:=by funext i;exact MvPolynomial.eval_X i
  rw [E,levelOneQuarticGeneric_physical B,levelOneSecondaryGeneric_physical]
  rfl

#print axioms level_one_chemical_resultant_eval
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
