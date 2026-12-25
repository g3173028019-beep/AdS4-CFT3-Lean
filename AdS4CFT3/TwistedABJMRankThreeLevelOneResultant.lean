import AdS4CFT3.TwistedABJMRankThreeLevelOneFullyPolynomial
import AdS4CFT3.TwistedABJMRankThreeLevelOneQuarticLeading
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.ComputeDegree
/-! # Fixed-degree resultant of the universal physical square equations
The level-one isolated-square physical equations have been reduced
to a true quartic and a true joint polynomial of degree at most six.
The fixed (4,6) Sylvester resultant certifies their no-common-root
condition whenever the quartic leading coefficient is nonzero.
Importantly the degrees are fixed rather than parameter-dependent:
the resultant is thereby a polynomial expression in chemical
fugacities, suitable for generic parameter exclusion. -/
noncomputable section
open scoped Classical Polynomial
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Polynomial Finset

def levelOneSquareActualQuarticPolynomial(Y:Flavors):ℂ[X]:=
  C (levelOneQuarticLeading Y)*X^4+C (levelOneQuarticCoeff3 Y)*X^3+
    C (levelOneQuarticCoeff2 Y)*X^2+C (levelOneQuarticCoeff1 Y)*X+C (levelOneQuarticCoeff0 Y)

def levelOneSquareANPoly(Y:Flavors):ℂ[X]:=
  C (Y 0*Y 1)*(1-C (Y 2)*X)*(1-C (Y 3)*X)
def levelOneSquareADPoly(Y:Flavors):ℂ[X]:=(C (Y 0)-X)*(C (Y 1)-X)
def levelOneSquareBN0Poly(Y:Flavors):ℂ[X]:=(1-C (Y 0*(Y 2)^2)*X)*(C (Y 1)-X)
def levelOneSquareBDPoly(Y:Flavors):ℂ[X]:=(1-C (Y 2)*X)*(C (Y 1)-C (Y 0*Y 2)*X)
def levelOneSquareCN0Poly(Y:Flavors):ℂ[X]:=C (Y 0*Y 1)*(X-C (Y 2*Y 3))*(X-C ((Y 3)^2))
def levelOneSquareCDPoly(Y:Flavors):ℂ[X]:=(C (Y 0)*X-C (Y 3))*(C (Y 1)*X-C (Y 3))

def levelOneSquareActualSecondaryPolynomial(Y:Flavors):ℂ[X]:=
  X*C (Y 0*Y 2*levelOneSquareExteriorMutualNum Y*Y 0*Y 1)*(1-C (Y 3)*X)*
    (C (Y 0)*levelOneSquareCN0Poly Y*levelOneSquareBDPoly Y-levelOneSquareBN0Poly Y*levelOneSquareCDPoly Y)*
    C (Y 0-Y 1)-
    C (Y 0*Y 1*(Y 2-Y 3)*levelOneSquareExteriorMutualDen Y)*(C (Y 1)-C (Y 0*Y 2)*X)*
      (C (Y 0*Y 2)*levelOneSquareANPoly Y*levelOneSquareCDPoly Y-
        C (Y 0)*levelOneSquareCN0Poly Y*levelOneSquareADPoly Y)

theorem level_one_square_actual_quartic_eval {Y:Flavors}(B:balanced Y)(z:ℂ):
    (levelOneSquareActualQuarticPolynomial Y).eval z=levelOneSquareQuartic Y z:=by
  rw [level_one_quartic_expansion B]
  simp [levelOneSquareActualQuarticPolynomial]

theorem level_one_square_actual_secondary_eval (Y:Flavors)(z:ℂ):
    (levelOneSquareActualSecondaryPolynomial Y).eval z=levelOneSquareJointSecondary Y z:=by
  unfold levelOneSquareActualSecondaryPolynomial levelOneSquareJointSecondary levelOneSquareANPoly
    levelOneSquareADPoly levelOneSquareBN0Poly levelOneSquareBDPoly levelOneSquareCN0Poly levelOneSquareCDPoly
    levelOneSquareAN levelOneSquareAD levelOneSquareBN0 levelOneSquareBD levelOneSquareCN0 levelOneSquareCD
  simp only [eval_mul,eval_sub,eval_C,eval_X,eval_one]
  ring

theorem level_one_quartic_natDegree {Y:Flavors}(H:levelOneQuarticLeading Y≠0):
    (levelOneSquareActualQuarticPolynomial Y).natDegree=4:=by
  unfold levelOneSquareActualQuarticPolynomial
  compute_degree! <;> exact H

theorem level_one_secondary_natDegree_le (Y:Flavors):
    (levelOneSquareActualSecondaryPolynomial Y).natDegree≤6:=by
  unfold levelOneSquareActualSecondaryPolynomial levelOneSquareANPoly levelOneSquareADPoly
    levelOneSquareBN0Poly levelOneSquareBDPoly levelOneSquareCN0Poly levelOneSquareCDPoly
  compute_degree!

def levelOneSquareResultant(Y:Flavors):ℂ:=
  (levelOneSquareActualQuarticPolynomial Y).resultant (levelOneSquareActualSecondaryPolynomial Y) 4 6

theorem level_one_resultant_product_formula {Y:Flavors}(H:levelOneQuarticLeading Y≠0):
    levelOneSquareResultant Y=(levelOneSquareActualQuarticPolynomial Y).leadingCoeff^6*
      ((levelOneSquareActualQuarticPolynomial Y).roots.map (levelOneSquareActualSecondaryPolynomial Y).eval).prod:=by
  unfold levelOneSquareResultant
  rw [←level_one_quartic_natDegree H]
  exact Polynomial.resultant_eq_prod_eval _ _ _ (level_one_secondary_natDegree_le Y) (IsAlgClosed.splits _)

theorem level_one_resultant_nonzero_excludes_common_root {Y:Flavors}(B:balanced Y)
    (H:levelOneQuarticLeading Y≠0)(R:levelOneSquareResultant Y≠0){z:ℂ}
    (P:levelOneSquareQuartic Y z=0)(Q:levelOneSquareJointSecondary Y z=0):False:=by
  have p0:(levelOneSquareActualQuarticPolynomial Y)≠0:=by
    intro E;have D:=level_one_quartic_natDegree H;rw [E,natDegree_zero] at D;omega
  have P':(levelOneSquareActualQuarticPolynomial Y).eval z=0:=by
    rw [level_one_square_actual_quartic_eval B];exact P
  have Q':(levelOneSquareActualSecondaryPolynomial Y).eval z=0:=by
    rw [level_one_square_actual_secondary_eval];exact Q
  have M:z∈(levelOneSquareActualQuarticPolynomial Y).roots:=
    (mem_roots p0).mpr P'
  have E:0∈((levelOneSquareActualQuarticPolynomial Y).roots.map (levelOneSquareActualSecondaryPolynomial Y).eval):=
    Multiset.mem_map.mpr ⟨z,M,Q'⟩
  apply R
  rw [level_one_resultant_product_formula H,Multiset.prod_eq_zero E,mul_zero]

theorem level_one_resultant_nonzero_of_no_common_roots {Y:Flavors}(B:balanced Y)
    (H:levelOneQuarticLeading Y≠0)
    (No:∀z:ℂ,levelOneSquareQuartic Y z=0→levelOneSquareJointSecondary Y z=0→False):
    levelOneSquareResultant Y≠0:=by
  have p0:(levelOneSquareActualQuarticPolynomial Y)≠0:=by
    intro E;have D:=level_one_quartic_natDegree H;rw [E,natDegree_zero] at D;omega
  rw [level_one_resultant_product_formula H]
  apply mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr p0))
  apply Multiset.prod_ne_zero
  intro U
  obtain ⟨z,M,E⟩:=Multiset.mem_map.mp U
  have P':(levelOneSquareActualQuarticPolynomial Y).eval z=0:=(mem_roots p0).mp M
  have Q':(levelOneSquareActualSecondaryPolynomial Y).eval z=0:=E
  exact No z ((level_one_square_actual_quartic_eval B z).symm.trans P')
    ((level_one_square_actual_secondary_eval _ _).symm.trans Q')

#print axioms level_one_resultant_nonzero_excludes_common_root
#print axioms level_one_resultant_nonzero_of_no_common_roots
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
