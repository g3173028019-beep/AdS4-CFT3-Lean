import AdS4CFT3.TwistedABJMCharacteristicResultantPhysicalRegularity
import AdS4CFT3.TwistedABJMQuotientRootRealization
/-! # All-rank physical divisor and Weyl resultant polynomials

In the genuine 2N-dimensional symmetric coefficient chart
the products detecting simultaneous Weyl distinctness and
matter regularity are literal polynomials with fixed
resultant matrix sizes. Evaluating at any actual two-node
characteristic coefficient point gives the exact root
products, even at coalescing roots. Combining the matter
polynomial with the true quotient determinant removes
precisely the zero-weight and matter-singular quotient
zeros, not all same-node repeated spectra indiscriminately. -/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
variable {N:ℕ}

def quotientMatterFactorsR {R:Type*}[CommRing R](Y Yi:Fin 4→R)(c:CoeffIndex N→R):R:=
  let P:=monicCoefficientPoly (lowerTuple c)
  let Q:=monicCoefficientPoly (upperTuple c)
  P.eval 0*Q.eval 0*
    ∏a:Fin 4,P.resultant (Q.comp (C (if a.val<2 then Y a else Yi a)*X)) N N

def quotientWeylFactorsR {R:Type*}[CommRing R](c:CoeffIndex N→R):R:=
  let P:=monicCoefficientPoly (lowerTuple c)
  let Q:=monicCoefficientPoly (upperTuple c)
  P.resultant P.derivative N (N-1)*Q.resultant Q.derivative N (N-1)

theorem quotient_matter_factors_map {R S:Type*}[CommRing R][CommRing S]
    (f:R→+*S)(Y Yi:Fin 4→R)(c:CoeffIndex N→R):
    f (quotientMatterFactorsR Y Yi c)=quotientMatterFactorsR (f∘Y) (f∘Yi) (f∘c):=by
  unfold quotientMatterFactorsR
  simp only [map_mul,map_prod]
  have P:(monicCoefficientPoly (lowerTuple c)).map f=monicCoefficientPoly (lowerTuple (f∘c)):=monicCoefficientPoly_map f _
  have Q:(monicCoefficientPoly (upperTuple c)).map f=monicCoefficientPoly (upperTuple (f∘c)):=monicCoefficientPoly_map f _
  congr 1
  · rw [←P,←Q,eval_map,eval_map]
    simp [eval₂_at_zero,←coeff_zero_eq_eval_zero]
  · apply prod_congr rfl
    intro a ha
    rw [←resultant_map_map,Polynomial.map_comp,Polynomial.map_mul,map_C,map_X,P,Q]
    fin_cases a <;> rfl

theorem quotient_weyl_factors_map {R S:Type*}[CommRing R][CommRing S]
    (f:R→+*S)(c:CoeffIndex N→R):
    f (quotientWeylFactorsR c)=quotientWeylFactorsR (f∘c):=by
  unfold quotientWeylFactorsR
  simp only [map_mul,←resultant_map_map]
  have P:(monicCoefficientPoly (lowerTuple c)).map f=monicCoefficientPoly (lowerTuple (f∘c)):=monicCoefficientPoly_map f _
  have Q:(monicCoefficientPoly (upperTuple c)).map f=monicCoefficientPoly (upperTuple (f∘c)):=monicCoefficientPoly_map f _
  rw [←derivative_map,←derivative_map,P,Q]

def quotientMatterFactorsPolynomial(N:ℕ)(Y:Flavors):MvPolynomial (CoeffIndex N) ℂ:=
  quotientMatterFactorsR (MvPolynomial.C∘Y) (fun a=>MvPolynomial.C ((Y a)⁻¹)) MvPolynomial.X

def quotientWeylFactorsPolynomial(N:ℕ):MvPolynomial (CoeffIndex N) ℂ:=
  quotientWeylFactorsR MvPolynomial.X

theorem quotient_matter_factors_polynomial_eval(Y:Flavors)(c:CoeffPoint N):
    MvPolynomial.eval c (quotientMatterFactorsPolynomial N Y)=quotientMatterFactorsR Y (fun a=>(Y a)⁻¹) c:=by
  unfold quotientMatterFactorsPolynomial
  rw [quotient_matter_factors_map]
  simp [Function.comp_def]

theorem quotient_weyl_factors_polynomial_eval(c:CoeffPoint N):
    MvPolynomial.eval c (quotientWeylFactorsPolynomial N)=quotientWeylFactorsR c:=by
  unfold quotientWeylFactorsPolynomial
  rw [quotient_weyl_factors_map]
  simp [Function.comp_def]

theorem quotient_characteristic_matter_factors_actual(Y:Flavors)(z:CoeffPoint N):
    quotientMatterFactorsR Y (fun a=>(Y a)⁻¹) (coefficientMap z)=
      actualMatterResultantProduct Y (lowerTuple z) (upperTuple z):=by
  unfold quotientMatterFactorsR actualMatterResultantProduct
  change (monicCoefficientPoly (lowerCoefficients (characteristic (lowerTuple z)))).eval 0*
      (monicCoefficientPoly (lowerCoefficients (characteristic (upperTuple z)))).eval 0*
      (∏a:Fin 4,(monicCoefficientPoly (lowerCoefficients (characteristic (lowerTuple z)))).resultant
        ((monicCoefficientPoly (lowerCoefficients (characteristic (upperTuple z)))).comp
          (C (if a.val<2 then Y a else (Y a)⁻¹)*X)) N N)=_
  rw [actual_characteristic_coefficient_chart,actual_characteristic_coefficient_chart]

theorem quotient_characteristic_weyl_factors_actual(z:CoeffPoint N):
    quotientWeylFactorsR (coefficientMap z)=
      (characteristic (lowerTuple z)).resultant (characteristic (lowerTuple z)).derivative N (N-1)*
      (characteristic (upperTuple z)).resultant (characteristic (upperTuple z)).derivative N (N-1):=by
  unfold quotientWeylFactorsR
  change (monicCoefficientPoly (lowerCoefficients (characteristic (lowerTuple z)))).resultant
      (monicCoefficientPoly (lowerCoefficients (characteristic (lowerTuple z)))).derivative N (N-1)*
      (monicCoefficientPoly (lowerCoefficients (characteristic (upperTuple z)))).resultant
      (monicCoefficientPoly (lowerCoefficients (characteristic (upperTuple z)))).derivative N (N-1)=_
  rw [actual_characteristic_coefficient_chart,actual_characteristic_coefficient_chart]

theorem quotient_matter_polynomial_detects_regular(Y:Flavors)(ny:∀a,Y a≠0)(z:CoeffPoint N):
    MvPolynomial.eval (coefficientMap z) (quotientMatterFactorsPolynomial N Y)≠0↔
      configurationRegular Y (lowerTuple z) (upperTuple z):=by
  rw [quotient_matter_factors_polynomial_eval,quotient_characteristic_matter_factors_actual,
    actual_matter_resultant_product_nonzero_iff Y ny]

theorem quotient_weyl_polynomial_detects_distinct(z:CoeffPoint N):
    MvPolynomial.eval (coefficientMap z) (quotientWeylFactorsPolynomial N)≠0↔
      Function.Injective (lowerTuple z)∧Function.Injective (upperTuple z):=by
  rw [quotient_weyl_factors_polynomial_eval,quotient_characteristic_weyl_factors_actual,
    mul_ne_zero_iff,characteristic_derivative_resultant_nonzero_iff,characteristic_derivative_resultant_nonzero_iff]

def quotientNonzeroWeightSaturationPolynomial(N k:ℕ)(τ:ℂ)(Y:Flavors):MvPolynomial (CoeffIndex N) ℂ:=
  quotientMatterFactorsPolynomial N Y*quotientDeterminantPolynomial N k τ Y

theorem quotient_saturation_polynomial_detects_regular_nonzero_det(k:ℕ)(τ:ℂ)(Y:Flavors)
    (ny:∀a,Y a≠0)(z:CoeffPoint N):
    MvPolynomial.eval (coefficientMap z) (quotientNonzeroWeightSaturationPolynomial N k τ Y)≠0↔
    configurationRegular Y (lowerTuple z) (upperTuple z)∧
    (quotientJacobian k τ Y (coefficientMap z)).det≠0:=by
  simp only [quotientNonzeroWeightSaturationPolynomial,map_mul,mul_ne_zero_iff,
    quotient_matter_polynomial_detects_regular Y ny,quotient_determinant_polynomial_eval]

#print axioms quotient_matter_polynomial_detects_regular
#print axioms quotient_weyl_polynomial_detects_distinct
#print axioms quotient_saturation_polynomial_detects_regular_nonzero_det
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
