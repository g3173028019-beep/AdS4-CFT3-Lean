import AdS4CFT3.TwistedABJMRankThreeSquareClearedEquations
import AdS4CFT3.TwistedABJMReducedCollisionCertificate
/-! # Finite polynomial certificates for actual isolated square exclusion
All eight cleared exterior numerator/denominator functions are
quadratic in the remaining holonomy ratio. The two genuine reduced
cyclic constraints therefore give two explicit univariate
polynomials. For each allowed exterior ratio branch the original
four denominator regularities and four numerator regularities
preclude every root of their product. A gcd dividing a power of
that genuine excluded-factor product is sufficient to rule out
the physical isolated square. This is a computable exact
certificate for arbitrary positive level and topological phase,
not a numerical root search or a sufficient condition for a
singular branch to exist. -/
noncomputable section
open scoped Classical Polynomial
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Polynomial Finset

def edgeNumPolynomial(Y:Flavors)(x y:Polynomial ℂ):Polynomial ℂ:=
  (x-C (Y 2)*y)*(x-C (Y 3)*y)
def edgeDenPolynomial(Y:Flavors)(x y:Polynomial ℂ):Polynomial ℂ:=
  (C (Y 0)*x-y)*(C (Y 1)*x-y)
def squareHomNumPolynomial(Y:Flavors)(x y:Polynomial ℂ):Polynomial ℂ:=
  C (Y 0*Y 1)*edgeNumPolynomial Y x y

structure ExteriorPolynomialFractions where
  na:Polynomial ℂ
  da:Polynomial ℂ
  nb:Polynomial ℂ
  db:Polynomial ℂ
  nc:Polynomial ℂ
  dc:Polynomial ℂ
  nd:Polynomial ℂ
  dd:Polynomial ℂ
  ns:Polynomial ℂ

def rankThreeExteriorPolynomials(k:ℕ)(τ:ℂ)(Y:Flavors)(r:ℂ):ExteriorPolynomialFractions where
  na:=squareHomNumPolynomial Y 1 X
  da:=edgeDenPolynomial Y 1 X
  nb:=C (((Y 0*Y 2)⁻¹)^k)*squareHomNumPolynomial Y 1 (X*C (Y 0)*C (Y 2))
  db:=edgeDenPolynomial Y 1 (X*C (Y 0)*C (Y 2))
  nc:=C (τ*((Y 2)⁻¹)^k)*squareHomNumPolynomial Y (X*C (Y 2)) (C r)
  dc:=edgeDenPolynomial Y (X*C (Y 2)) (C r)
  nd:=C (τ*(Y 1)^k)*squareHomNumPolynomial Y X (C (Y 1*r))
  dd:=edgeDenPolynomial Y X (C (Y 1*r))
  ns:=C τ*X^k*squareHomNumPolynomial Y 1 X*
    squareHomNumPolynomial Y 1 (X*C (Y 0)*C (Y 2))*C (matter Y r)

namespace ExteriorPolynomialFractions
def first(E:ExteriorPolynomialFractions):Polynomial ℂ:=E.na*E.nb*E.dc*E.dd-E.nc*E.nd*E.da*E.db
def second(E:ExteriorPolynomialFractions)(K:ℂ):Polynomial ℂ:=
  E.ns*(E.nc*E.db-E.nb*E.dc)-C K*E.nb*E.db*(E.na*E.dc-E.nc*E.da)
def excluded(E:ExteriorPolynomialFractions):Polynomial ℂ:=E.na*E.da*E.nb*E.db*E.nc*E.dc*E.nd*E.dd

def atValue(E:ExteriorPolynomialFractions)(z:ℂ):ExteriorFractions where
  na:=E.na.eval z
  da:=E.da.eval z
  nb:=E.nb.eval z
  db:=E.db.eval z
  nc:=E.nc.eval z
  dc:=E.dc.eval z
  nd:=E.nd.eval z
  dd:=E.dd.eval z
  ns:=E.ns.eval z

theorem first_eval (E:ExteriorPolynomialFractions)(z:ℂ):
    E.first.eval z=(E.atValue z).firstPolynomialValue:=by
  simp [first,atValue,ExteriorFractions.firstPolynomialValue]
theorem second_eval (E:ExteriorPolynomialFractions)(K z:ℂ):
    (E.second K).eval z=(E.atValue z).secondPolynomialValue K:=by
  simp [second,atValue,ExteriorFractions.secondPolynomialValue]
end ExteriorPolynomialFractions

theorem exterior_polynomials_evaluate(k:ℕ)(τ:ℂ)(Y:Flavors)(r z:ℂ):
    (rankThreeExteriorPolynomials k τ Y r).atValue z=rankThreeExteriorFractions k τ Y z r:=by
  simp only [rankThreeExteriorPolynomials,ExteriorPolynomialFractions.atValue,rankThreeExteriorFractions,
    squareHomNumPolynomial,edgeNumPolynomial,edgeDenPolynomial,squareHomNum,edgeNum,edgeDen,
    eval_mul,eval_sub,eval_C,eval_X,eval_one,eval_pow]

theorem exterior_excluded_value_nonzero(k:ℕ)(τ:ℂ)(nt:τ≠0){Y:Flavors}
    (ny:∀a,Y a≠0){z r:ℂ}(H:rankThreeAdmissibleRatios Y z r):
    ((rankThreeExteriorPolynomials k τ Y r).excluded).eval z≠0:=by
  let E:=rankThreeExteriorPolynomials k τ Y r
  obtain ⟨a,b,c,d,A,B,C,D,_⟩:=rank_three_fraction_values k τ ny H
  have an: (E.atValue z).na≠0:=by
    rw [exterior_polynomials_evaluate]
    intro E
    rw [E,zero_div] at A
    exact (torus_matter_nz Y _ H.2.2.1 ny) A.symm
  have bn: (E.atValue z).nb≠0:=by
    rw [exterior_polynomials_evaluate]
    intro E
    rw [E,zero_div] at B
    exact (mul_ne_zero (pow_ne_zero _ (inv_ne_zero (mul_ne_zero (ny 0) (ny 2))))
      (torus_matter_nz Y _ H.2.2.2.1 ny)) B.symm
  have cn: (E.atValue z).nc≠0:=by
    rw [exterior_polynomials_evaluate]
    intro E
    rw [E,zero_div] at C
    exact (mul_ne_zero (mul_ne_zero nt (pow_ne_zero _ (inv_ne_zero (ny 2))))
      (torus_matter_nz Y _ H.2.2.2.2.1 ny)) C.symm
  have dn: (E.atValue z).nd≠0:=by
    rw [exterior_polynomials_evaluate]
    intro E
    rw [E,zero_div] at D
    exact (mul_ne_zero (mul_ne_zero nt (pow_ne_zero _ (ny 1)))
      (torus_matter_nz Y _ H.2.2.2.2.2.1 ny)) D.symm
  have a':(E.atValue z).da≠0:=by rw [exterior_polynomials_evaluate];exact a
  have b':(E.atValue z).db≠0:=by rw [exterior_polynomials_evaluate];exact b
  have c':(E.atValue z).dc≠0:=by rw [exterior_polynomials_evaluate];exact c
  have d':(E.atValue z).dd≠0:=by rw [exterior_polynomials_evaluate];exact d
  simpa only [E,ExteriorPolynomialFractions.atValue,ExteriorPolynomialFractions.excluded,eval_mul] using
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero an a') bn) b') cn) c') dn) d'

theorem rank_three_actual_reduced_common_roots(k:ℕ)(τ:ℂ)(nt:τ≠0)
    {Y:Flavors}(ny:∀a,Y a≠0){z r:ℂ}(H:rankThreeAdmissibleRatios Y z r)
    (P:rankThreeReducedA Y z*rankThreeReducedB k Y z=
      rankThreeReducedC k τ Y z r*rankThreeReducedD k τ Y z r)
    (Q:rankThreeReducedScale k τ Y z r*(rankThreeReducedC k τ Y z r-rankThreeReducedB k Y z)=
      squareFlavorK Y*rankThreeReducedB k Y z*(rankThreeReducedA Y z-rankThreeReducedC k τ Y z r)):
    let E:=rankThreeExteriorPolynomials k τ Y r
    E.first.eval z=0∧(E.second (squareFlavorK Y)).eval z=0∧E.excluded.eval z≠0:=by
  obtain ⟨A,B⟩:=original_rank_three_square_reduced_equations_clear k τ ny H P Q
  refine ⟨?_,?_,exterior_excluded_value_nonzero k τ nt ny H⟩
  · rw [ExteriorPolynomialFractions.first_eval,exterior_polynomials_evaluate];exact A
  · rw [ExteriorPolynomialFractions.second_eval,exterior_polynomials_evaluate];exact B

def rankThreeSquareGcdCertificate(k:ℕ)(τ:ℂ)(Y:Flavors):Prop:=
  ∀r:ℂ,τ^3*(Y 0*Y 1)^k*r^k=1→
    ∃m:ℕ,let E:=rankThreeExteriorPolynomials k τ Y r
      gcd E.first (E.second (squareFlavorK Y))∣E.excluded^m

theorem rank_three_square_gcd_excludes_physical_reduced_roots
    {k:ℕ}{τ:ℂ}(nt:τ≠0){Y:Flavors}(ny:∀a,Y a≠0)
    (G:rankThreeSquareGcdCertificate k τ Y){z r:ℂ}(H:rankThreeAdmissibleRatios Y z r)
    (R:τ^3*(Y 0*Y 1)^k*r^k=1)
    (P:rankThreeReducedA Y z*rankThreeReducedB k Y z=
      rankThreeReducedC k τ Y z r*rankThreeReducedD k τ Y z r)
    (Q:rankThreeReducedScale k τ Y z r*(rankThreeReducedC k τ Y z r-rankThreeReducedB k Y z)=
      squareFlavorK Y*rankThreeReducedB k Y z*(rankThreeReducedA Y z-rankThreeReducedC k τ Y z r)):False:=by
  let E:=rankThreeExteriorPolynomials k τ Y r
  obtain ⟨A,B,C⟩:=rank_three_actual_reduced_common_roots k τ nt ny H P Q
  obtain ⟨m,T⟩:=G r R
  exact C (gcd_power_den_excludes_common_regular_root E.first (E.second (squareFlavorK Y)) E.excluded m T z A B)

#print axioms rank_three_square_gcd_excludes_physical_reduced_roots
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
