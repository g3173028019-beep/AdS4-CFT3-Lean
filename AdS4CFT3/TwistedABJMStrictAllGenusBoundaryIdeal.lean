import AdS4CFT3.TwistedABJMNonzeroWeightWeylNullstellensatzEquivalence
import AdS4CFT3.TwistedABJMPrincipalGeneralStrictBoundary
/-! # Exact all-genus strict boundary ideal, including zero-handle quotients

For genus zero and one, the genus≥2 zero-determinant
suppression is unavailable. The true strict condition is
that every matter-regular quotient zero has both Weyl
distinct spectra and nonzero quotient determinant.
Use the product of the actual Weyl-resultant polynomial
and determinant polynomial as the defect equation, and
saturate only by the matter/nonzero-root product.

This differs essentially from the nonzero-handle Weyl
boundary ideal, which saturates by the determinant.
The two criteria serve the respective full-index
continuity theorems with their precise genus restrictions. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
variable {N:ℕ}

def quotientBadLocusEquations(N k:ℕ)(τ:ℂ)(Y:Flavors)
    (defect sat:MvPolynomial (CoeffIndex N) ℂ):WeylBoundaryEquation N→WeylBoundaryPolynomial N
  | some (some u)=>MvPolynomial.rename some (quotientRowPolynomial k τ Y u)
  | some none=>MvPolynomial.rename some defect
  | none=>MvPolynomial.X none*MvPolynomial.rename some sat-1

theorem quotient_bad_locus_common_zero_iff(k:ℕ)(τ:ℂ)(Y:Flavors)
    (defect sat:MvPolynomial (CoeffIndex N) ℂ):
    (∃v:WeylBoundaryVariable N→ℂ,∀i:WeylBoundaryEquation N,
      MvPolynomial.eval v (quotientBadLocusEquations N k τ Y defect sat i)=0)↔
    ∃c:CoeffPoint N,quotientRows k τ Y c=0∧MvPolynomial.eval c defect=0∧MvPolynomial.eval c sat≠0:=by
  have E(v:WeylBoundaryVariable N→ℂ):
      (∀i:WeylBoundaryEquation N,MvPolynomial.eval v (quotientBadLocusEquations N k τ Y defect sat i)=0)↔
      quotientRows k τ Y (boundaryCoefficientPoint v)=0∧
      MvPolynomial.eval (boundaryCoefficientPoint v) defect=0∧
      v none*MvPolynomial.eval (boundaryCoefficientPoint v) sat=1:=by
    have E1(u:CoeffIndex N):MvPolynomial.eval v (quotientBadLocusEquations N k τ Y defect sat (some (some u)))=
        quotientRows k τ Y (boundaryCoefficientPoint v) u:=by
      unfold quotientBadLocusEquations
      rw [MvPolynomial.eval_rename,quotientRowPolynomial_eval]
      rfl
    have E2:MvPolynomial.eval v (quotientBadLocusEquations N k τ Y defect sat (some none))=
        MvPolynomial.eval (boundaryCoefficientPoint v) defect:=by
      unfold quotientBadLocusEquations
      rw [MvPolynomial.eval_rename]
      rfl
    have E3:MvPolynomial.eval v (quotientBadLocusEquations N k τ Y defect sat none)=
        v none*MvPolynomial.eval (boundaryCoefficientPoint v) sat-1:=by
      unfold quotientBadLocusEquations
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
  constructor
  · rintro ⟨v,V⟩
    obtain ⟨Q,W,S⟩:=(E v).mp V
    refine ⟨boundaryCoefficientPoint v,Q,W,?_⟩
    intro H
    rw [H,mul_zero] at S
    exact zero_ne_one S
  · rintro ⟨c,Q,W,S⟩
    let v:WeylBoundaryVariable N→ℂ:=fun i=>match i with
      | some u=>c u
      | none=>(MvPolynomial.eval c sat)⁻¹
    exact ⟨v,(E v).mpr ⟨Q,W,inv_mul_cancel₀ S⟩⟩

def strictPhysicalBoundaryEquations(N k:ℕ)(τ:ℂ)(Y:Flavors):
    WeylBoundaryEquation N→WeylBoundaryPolynomial N:=
  quotientBadLocusEquations N k τ Y
    (quotientWeylFactorsPolynomial N*quotientDeterminantPolynomial N k τ Y)
    (quotientMatterFactorsPolynomial N Y)

theorem strict_boundary_common_zero_iff(N k:ℕ)(τ:ℂ)(Y:Flavors)(ny:∀a,Y a≠0):
    (∃v:WeylBoundaryVariable N→ℂ,∀i:WeylBoundaryEquation N,
      MvPolynomial.eval v (strictPhysicalBoundaryEquations N k τ Y i)=0)↔
    ∃z:CoeffPoint N,configurationRegular Y (lowerTuple z) (upperTuple z)∧
      quotientRows k τ Y (coefficientMap z)=0∧
      ¬(Function.Injective (lowerTuple z)∧Function.Injective (upperTuple z)∧
        (quotientJacobian k τ Y (coefficientMap z)).det≠0):=by
  unfold strictPhysicalBoundaryEquations
  rw [quotient_bad_locus_common_zero_iff]
  constructor
  · rintro ⟨c,Q,Bad,M⟩
    obtain ⟨z,E⟩:=coefficientMap_surjective N c
    rw [←E] at Q Bad M
    refine ⟨z,(quotient_matter_polynomial_detects_regular Y ny z).mp M,Q,?_⟩
    rintro ⟨X,Z,D⟩
    have W: MvPolynomial.eval (coefficientMap z) (quotientWeylFactorsPolynomial N)≠0:=
      (quotient_weyl_polynomial_detects_distinct z).mpr ⟨X,Z⟩
    rw [map_mul,quotient_determinant_polynomial_eval] at Bad
    exact mul_ne_zero W D Bad
  · rintro ⟨z,R,Q,Bad⟩
    refine ⟨coefficientMap z,Q,?_,(quotient_matter_polynomial_detects_regular Y ny z).mpr R⟩
    by_contra E
    rw [map_mul,quotient_determinant_polynomial_eval] at E
    have XZ:=(quotient_weyl_polynomial_detects_distinct z).mp (left_ne_zero_of_mul E)
    exact Bad ⟨XZ.1,XZ.2,right_ne_zero_of_mul E⟩

theorem strict_physical_boundary_iff_no_common_zero(N k:ℕ)(τ:ℂ)(Y:Flavors)(ny:∀a,Y a≠0):
    strictPhysicalBoundaryExcludedAtRank N k τ Y↔
    ¬∃v:WeylBoundaryVariable N→ℂ,∀i:WeylBoundaryEquation N,
      MvPolynomial.eval v (strictPhysicalBoundaryEquations N k τ Y i)=0:=by
  rw [strict_boundary_common_zero_iff N k τ Y ny]
  constructor
  · intro H
    rintro ⟨z,R,Q,Bad⟩
    exact Bad (H z R Q)
  · intro H z R Q
    by_contra Bad
    exact H ⟨z,R,Q,Bad⟩

theorem strict_physical_boundary_iff_exact_identity(N k:ℕ)(τ:ℂ)(Y:Flavors)(ny:∀a,Y a≠0):
    strictPhysicalBoundaryExcludedAtRank N k τ Y↔
    ∃A:WeylBoundaryEquation N→WeylBoundaryPolynomial N,
      ∑i:WeylBoundaryEquation N,A i*strictPhysicalBoundaryEquations N k τ Y i=1:=by
  rw [strict_physical_boundary_iff_no_common_zero N k τ Y ny,finite_complex_polynomial_no_zero_iff_identity]

#print axioms strict_boundary_common_zero_iff
#print axioms strict_physical_boundary_iff_exact_identity
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
