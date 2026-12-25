import AdS4CFT3.TwistedABJMNonzeroWeightWeylBoundaryExactIdeal
import AdS4CFT3.TwistedABJMActiveQuotientFinity

/-! # Exact saturated entire physical active polynomial system

Saturate the actual quotient rows by the product of
the genuine matter regularity polynomial, nonzero
quotient determinant, and both Weyl discriminants.
One extra variable is constrained to be the exact
multiplicative inverse of that product. The common
complex zero set is canonically equivalent to the
entire actual active quotient spectrum, without
singular or Weyl-boundary roots, branch charts,
omitted-root hypotheses, or multiplicity ambiguity.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
variable {N k:ℕ}{τ:ℂ}{Y:Flavors}

def actualActiveSaturationPolynomial(N k:ℕ)(τ:ℂ)(Y:Flavors):MvPolynomial (CoeffIndex N) ℂ:=
  quotientNonzeroWeightSaturationPolynomial N k τ Y*quotientWeylFactorsPolynomial N

def actualActiveSaturatedEquations(N k:ℕ)(τ:ℂ)(Y:Flavors):
    WeylBoundaryVariable N→WeylBoundaryPolynomial N
  | some u=>MvPolynomial.rename some (quotientRowPolynomial k τ Y u)
  | none=>MvPolynomial.X none*MvPolynomial.rename some (actualActiveSaturationPolynomial N k τ Y)-1

theorem actual_active_quotient_saturation_iff(ny:∀a,Y a≠0)(B:balanced Y)(c:CoeffPoint N):
    ActiveQuotientVacuum k τ Y c↔quotientRows k τ Y c=0∧
      MvPolynomial.eval c (actualActiveSaturationPolynomial N k τ Y)≠0:=by
  constructor
  · intro A
    obtain ⟨z,R,E⟩:=(true_finite_Weyl_quotient_surjects ny B c).mp A.1
    refine ⟨A.1.2,?_⟩
    rw [←E,actualActiveSaturationPolynomial,map_mul,mul_ne_zero_iff]
    exact ⟨(quotient_saturation_polynomial_detects_regular_nonzero_det k τ Y ny z).mpr
      ⟨R.2.2.1,by rw [E];exact A.2⟩,(quotient_weyl_polynomial_detects_distinct z).mpr ⟨R.1,R.2.1⟩⟩
  · rintro ⟨Q,S⟩
    obtain ⟨z,E⟩:=coefficientMap_surjective N c
    rw [←E,actualActiveSaturationPolynomial,map_mul,mul_ne_zero_iff] at S
    obtain ⟨R,D⟩:=(quotient_saturation_polynomial_detects_regular_nonzero_det k τ Y ny z).mp S.1
    obtain ⟨X,Z⟩:=(quotient_weyl_polynomial_detects_distinct z).mp S.2
    exact ⟨⟨by rw [←E];exact original_regular_root_quotientRegular X Z R,Q⟩,by rw [←E];exact D⟩

def ActualActiveSaturatedPoint(N k:ℕ)(τ:ℂ)(Y:Flavors):=
  {v:WeylBoundaryVariable N→ℂ//∀u,MvPolynomial.eval v (actualActiveSaturatedEquations N k τ Y u)=0}

theorem actual_active_saturated_equations_iff(v:WeylBoundaryVariable N→ℂ):
    (∀u,MvPolynomial.eval v (actualActiveSaturatedEquations N k τ Y u)=0)↔
      quotientRows k τ Y (boundaryCoefficientPoint v)=0∧
      v none*MvPolynomial.eval (boundaryCoefficientPoint v) (actualActiveSaturationPolynomial N k τ Y)=1:=by
  have E(u:CoeffIndex N):MvPolynomial.eval v (actualActiveSaturatedEquations N k τ Y (some u))=
      quotientRows k τ Y (boundaryCoefficientPoint v) u:=by
    unfold actualActiveSaturatedEquations
    rw [MvPolynomial.eval_rename,quotientRowPolynomial_eval]
    rfl
  have D:MvPolynomial.eval v (actualActiveSaturatedEquations N k τ Y none)=
      v none*MvPolynomial.eval (boundaryCoefficientPoint v) (actualActiveSaturationPolynomial N k τ Y)-1:=by
    unfold actualActiveSaturatedEquations
    rw [map_sub,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_rename,map_one]
    rfl
  constructor
  · intro A
    refine ⟨?_,sub_eq_zero.mp (D.symm.trans (A none))⟩
    funext u
    exact (E u).symm.trans (A (some u))
  · rintro ⟨Q,S⟩ u
    cases u with
    | none=>rw [D,S,sub_self]
    | some u=>rw [E,Q];rfl

def actualActiveSaturatedEquiv(ny:∀a,Y a≠0)(B:balanced Y):
    ActiveQuotientPoint N k τ Y≃ActualActiveSaturatedPoint N k τ Y where
  toFun c:=
    let s:=MvPolynomial.eval c.val (actualActiveSaturationPolynomial N k τ Y)
    let v:WeylBoundaryVariable N→ℂ:=fun u=>match u with | none=>s⁻¹ | some u=>c.val u
    ⟨v,(actual_active_saturated_equations_iff v).mpr
      ⟨c.property.1.2,inv_mul_cancel₀ ((actual_active_quotient_saturation_iff ny B c.val).mp c.property).2⟩⟩
  invFun v:=⟨boundaryCoefficientPoint v.val,(actual_active_quotient_saturation_iff ny B _).mpr
    ⟨((actual_active_saturated_equations_iff v.val).mp v.property).1,by
      intro E
      have H:=((actual_active_saturated_equations_iff v.val).mp v.property).2
      rw [E,mul_zero] at H
      exact zero_ne_one H⟩⟩
  left_inv c:=by rfl
  right_inv v:=by
    apply Subtype.ext
    funext u
    cases u with
    | some u=>rfl
    | none=>
      have H:=((actual_active_saturated_equations_iff v.val).mp v.property).2
      let s:=MvPolynomial.eval (boundaryCoefficientPoint v.val) (actualActiveSaturationPolynomial N k τ Y)
      have sn:s≠0:=by
        intro E
        change v.val none*s=1 at H
        rw [E,mul_zero] at H;exact zero_ne_one H
      change s⁻¹=v.val none
      apply mul_right_cancel₀ sn
      rw [inv_mul_cancel₀ sn,H]

theorem actual_active_saturated_projection(ny:∀a,Y a≠0)(B:balanced Y)(c:ActiveQuotientPoint N k τ Y):
    boundaryCoefficientPoint (actualActiveSaturatedEquiv ny B c).val=c.val:=rfl

#print axioms actual_active_quotient_saturation_iff
#print axioms actualActiveSaturatedEquiv
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
