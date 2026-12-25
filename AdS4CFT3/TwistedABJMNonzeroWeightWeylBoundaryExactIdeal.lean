import AdS4CFT3.TwistedABJMPhysicalQuotientResultantPolynomials
import AdS4CFT3.TwistedABJMPrincipalGeneralNonzeroLimit
import Mathlib.Algebra.MvPolynomial.Rename
/-! # Exact all-rank polynomial ideal for the nonzero-weight pure-Weyl boundary

The ideal has 2N+2 generators in 2N+1 complex variables:
the true 2N original quotient rows, a product of two
same-node Weyl derivative resultants, and the equation
inverting the product of all matter/nonzero-root factors
and the genuine quotient determinant. This is equivalent
to the existence of a matter-regular Weyl-degenerate
quotient zero of nonzero determinant. In particular it
does not incorrectly demand disappearance of zero-weight
degenerate roots at genus at least two.

By exact complex root realization, every common zero
has the stated physical interpretation. A polynomial
identity witness can now establish the actual required
nonzero-weight boundary exclusion for any rank. Such a
witness is not asserted to exist for arbitrary parameters. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
variable {N:ℕ}

abbrev WeylBoundaryVariable(N:ℕ):=Option (CoeffIndex N)
abbrev WeylBoundaryEquation(N:ℕ):=Option (Option (CoeffIndex N))
abbrev WeylBoundaryPolynomial(N:ℕ):=MvPolynomial (WeylBoundaryVariable N) ℂ

def nonzeroWeightWeylBoundaryEquations(N k:ℕ)(τ:ℂ)(Y:Flavors):
    WeylBoundaryEquation N→WeylBoundaryPolynomial N
  | some (some u)=>MvPolynomial.rename some (quotientRowPolynomial k τ Y u)
  | some none=>MvPolynomial.rename some (quotientWeylFactorsPolynomial N)
  | none=>MvPolynomial.X none*MvPolynomial.rename some (quotientNonzeroWeightSaturationPolynomial N k τ Y)-1

def boundaryCoefficientPoint(v:WeylBoundaryVariable N→ℂ):CoeffPoint N:=fun u=>v (some u)

theorem nonzero_weight_weyl_boundary_equations_zero_iff(k:ℕ)(τ:ℂ)(Y:Flavors)
    (v:WeylBoundaryVariable N→ℂ):
    (∀i:WeylBoundaryEquation N,MvPolynomial.eval v (nonzeroWeightWeylBoundaryEquations N k τ Y i)=0)↔
    quotientRows k τ Y (boundaryCoefficientPoint v)=0∧
      MvPolynomial.eval (boundaryCoefficientPoint v) (quotientWeylFactorsPolynomial N)=0∧
      v none*MvPolynomial.eval (boundaryCoefficientPoint v) (quotientNonzeroWeightSaturationPolynomial N k τ Y)=1:=by
  have E1(u:CoeffIndex N):MvPolynomial.eval v (nonzeroWeightWeylBoundaryEquations N k τ Y (some (some u)))=
      quotientRows k τ Y (boundaryCoefficientPoint v) u:=by
    unfold nonzeroWeightWeylBoundaryEquations
    rw [MvPolynomial.eval_rename,quotientRowPolynomial_eval]
    rfl
  have E2:MvPolynomial.eval v (nonzeroWeightWeylBoundaryEquations N k τ Y (some none))=
      MvPolynomial.eval (boundaryCoefficientPoint v) (quotientWeylFactorsPolynomial N):=by
    unfold nonzeroWeightWeylBoundaryEquations
    rw [MvPolynomial.eval_rename]
    rfl
  have E3:MvPolynomial.eval v (nonzeroWeightWeylBoundaryEquations N k τ Y none)=
      v none*MvPolynomial.eval (boundaryCoefficientPoint v) (quotientNonzeroWeightSaturationPolynomial N k τ Y)-1:=by
    unfold nonzeroWeightWeylBoundaryEquations
    rw [map_sub,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_rename,map_one]
    rfl
  constructor
  · intro H
    refine ⟨?_,?_,?_⟩
    · funext u
      rw [←E1]
      exact H (some (some u))
    · rw [←E2]
      exact H (some none)
    · apply sub_eq_zero.mp
      rw [←E3]
      exact H none
  · rintro ⟨Q,W,S⟩ i
    cases i with
    | none => rw [E3,S,sub_self]
    | some i =>
      cases i with
      | none => rw [E2,W]
      | some u => rw [E1,Q];rfl

theorem nonzero_weight_weyl_boundary_common_zero_iff(k:ℕ)(τ:ℂ)(Y:Flavors)(ny:∀a,Y a≠0):
    (∃v:WeylBoundaryVariable N→ℂ,∀i:WeylBoundaryEquation N,
      MvPolynomial.eval v (nonzeroWeightWeylBoundaryEquations N k τ Y i)=0)↔
    (∃z:CoeffPoint N,configurationRegular Y (lowerTuple z) (upperTuple z)∧
      quotientRows k τ Y (coefficientMap z)=0∧
      (quotientJacobian k τ Y (coefficientMap z)).det≠0∧
      ¬(Function.Injective (lowerTuple z)∧Function.Injective (upperTuple z))):=by
  constructor
  · rintro ⟨v,V⟩
    obtain ⟨Q,W,S⟩:=(nonzero_weight_weyl_boundary_equations_zero_iff k τ Y v).mp V
    obtain ⟨z,E⟩:=coefficientMap_surjective N (boundaryCoefficientPoint v)
    rw [←E] at Q W S
    have sn:MvPolynomial.eval (coefficientMap z) (quotientNonzeroWeightSaturationPolynomial N k τ Y)≠0:=by
      intro H;rw [H,mul_zero] at S;exact zero_ne_one S
    obtain ⟨R,D⟩:=(quotient_saturation_polynomial_detects_regular_nonzero_det k τ Y ny z).mp sn
    refine ⟨z,R,Q,D,?_⟩
    intro Inj
    exact (quotient_weyl_polynomial_detects_distinct z).mpr Inj W
  · rintro ⟨z,R,Q,D,W⟩
    let c:=coefficientMap z
    let s:=MvPolynomial.eval c (quotientNonzeroWeightSaturationPolynomial N k τ Y)
    have ns:s≠0:=(quotient_saturation_polynomial_detects_regular_nonzero_det k τ Y ny z).mpr ⟨R,D⟩
    let v:WeylBoundaryVariable N→ℂ:=fun i=>match i with | some u=>c u | none=>s⁻¹
    have E:boundaryCoefficientPoint v=c:=rfl
    refine ⟨v,(nonzero_weight_weyl_boundary_equations_zero_iff k τ Y v).mpr ?_⟩
    rw [E]
    refine ⟨Q,?_,inv_mul_cancel₀ ns⟩
    by_contra ne
    exact W ((quotient_weyl_polynomial_detects_distinct z).mp ne)

theorem pureWeyl_boundary_exclusion_iff_no_polynomial_common_zero(N k:ℕ)(τ:ℂ)(Y:Flavors)
    (ny:∀a,Y a≠0):
    pureWeylBoundaryExcludedAtRank N k τ Y↔
      ¬(∃v:WeylBoundaryVariable N→ℂ,∀i:WeylBoundaryEquation N,
        MvPolynomial.eval v (nonzeroWeightWeylBoundaryEquations N k τ Y i)=0):=by
  rw [nonzero_weight_weyl_boundary_common_zero_iff k τ Y ny]
  constructor
  · intro H
    rintro ⟨z,R,Q,D,W⟩
    exact W (H z R Q D)
  · intro H z R Q D
    by_contra W
    exact H ⟨z,R,Q,D,W⟩

theorem pureWeyl_boundary_exclusion_from_exact_identity(N k:ℕ)(τ:ℂ)(Y:Flavors)
    (ny:∀a,Y a≠0)(A:WeylBoundaryEquation N→WeylBoundaryPolynomial N)
    (H:∑i:WeylBoundaryEquation N,A i*nonzeroWeightWeylBoundaryEquations N k τ Y i=1):
    pureWeylBoundaryExcludedAtRank N k τ Y:=by
  apply (pureWeyl_boundary_exclusion_iff_no_polynomial_common_zero N k τ Y ny).mpr
  rintro ⟨v,V⟩
  have E:=congrArg (MvPolynomial.eval v) H
  simp only [map_sum,map_mul,V,mul_zero,sum_const_zero,map_one] at E
  exact zero_ne_one E

#print axioms nonzero_weight_weyl_boundary_common_zero_iff
#print axioms pureWeyl_boundary_exclusion_iff_no_polynomial_common_zero
#print axioms pureWeyl_boundary_exclusion_from_exact_identity
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
