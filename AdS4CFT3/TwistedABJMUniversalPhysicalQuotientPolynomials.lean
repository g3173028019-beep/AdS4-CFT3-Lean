import AdS4CFT3.TwistedABJMNonzeroWeightWeylNullstellensatzEquivalence
/-! # Universal coefficient-ring form of the physical Weyl-boundary ideal

Keep the chemical fugacities and their inverses as
independent coefficients of a commutative base ring.
The actual row polynomials, formal quotient determinant,
four matter resultant factors, and Weyl discriminant
product commute with every ring homomorphism. This
allows symbolic algebra in a parameter ring followed
by exact specialization to actual complex fugacities.

This construction does not assert generic absence of
Weyl quotient roots; it identifies the universal
polynomials for which a symbolic certificate must be
computed. In particular a certificate valid only at
one isolated numerical parameter is not promoted to
a generic statement by this naturality lemma. -/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial Matrix
variable {R S:Type*}[CommRing R][CommRing S]
variable {N:ℕ}

def quotientRowPolynomialR(k:ℕ)(τ:R)(Y Yi:Fin 4→R)(u:CoeffIndex N):
    MvPolynomial (CoeffIndex N) R:=
  match u with
  | .inl i=>(quotientLowerR k (MvPolynomial.C∘Y) (MvPolynomial.C∘Yi) MvPolynomial.X).coeff i.val
  | .inr j=>(quotientUpperR k (MvPolynomial.C τ) (MvPolynomial.C∘Y) (MvPolynomial.C∘Yi) MvPolynomial.X).coeff j.val

theorem quotient_row_polynomial_R_map(φ:R→+*S)(k:ℕ)(τ:R)(Y Yi:Fin 4→R)(u:CoeffIndex N):
    MvPolynomial.map φ (quotientRowPolynomialR k τ Y Yi u)=
      quotientRowPolynomialR k (φ τ) (φ∘Y) (φ∘Yi) u:=by
  cases u with
  | inl i =>
    unfold quotientRowPolynomialR
    rw [←coeff_map,quotientLowerR_map]
    simp [Function.comp_def]
  | inr j =>
    unfold quotientRowPolynomialR
    rw [←coeff_map,quotientUpperR_map]
    simp [Function.comp_def]

def formalQuotientJacobianPolynomialR (N k:ℕ)(τ:R)(Y Yi:Fin 4→R):
    Matrix (CoeffIndex N) (CoeffIndex N) (MvPolynomial (CoeffIndex N) R):=
  Matrix.of fun i j=>MvPolynomial.pderiv j (quotientRowPolynomialR k τ Y Yi i)

def quotientDeterminantPolynomialR(N k:ℕ)(τ:R)(Y Yi:Fin 4→R):MvPolynomial (CoeffIndex N) R:=
  (formalQuotientJacobianPolynomialR N k τ Y Yi).det

theorem formal_quotient_jacobian_R_map(φ:R→+*S)(N k:ℕ)(τ:R)(Y Yi:Fin 4→R):
    (formalQuotientJacobianPolynomialR N k τ Y Yi).map (MvPolynomial.map φ)=
      formalQuotientJacobianPolynomialR N k (φ τ) (φ∘Y) (φ∘Yi):=by
  apply Matrix.ext
  intro i j
  change MvPolynomial.map φ (MvPolynomial.pderiv j (quotientRowPolynomialR k τ Y Yi i))=_
  rw [←MvPolynomial.pderiv_map,quotient_row_polynomial_R_map]
  rfl

theorem quotient_determinant_polynomial_R_map(φ:R→+*S)(N k:ℕ)(τ:R)(Y Yi:Fin 4→R):
    MvPolynomial.map φ (quotientDeterminantPolynomialR N k τ Y Yi)=
      quotientDeterminantPolynomialR N k (φ τ) (φ∘Y) (φ∘Yi):=by
  unfold quotientDeterminantPolynomialR
  rw [RingHom.map_det]
  change ((formalQuotientJacobianPolynomialR N k τ Y Yi).map (MvPolynomial.map φ)).det=_
  rw [formal_quotient_jacobian_R_map]

def quotientMatterFactorsPolynomialR(N:ℕ)(Y Yi:Fin 4→R):MvPolynomial (CoeffIndex N) R:=
  quotientMatterFactorsR (MvPolynomial.C∘Y) (MvPolynomial.C∘Yi) MvPolynomial.X

def quotientWeylFactorsPolynomialR(N:ℕ):MvPolynomial (CoeffIndex N) R:=
  quotientWeylFactorsR MvPolynomial.X

theorem quotient_matter_polynomial_R_map(φ:R→+*S)(N:ℕ)(Y Yi:Fin 4→R):
    MvPolynomial.map φ (quotientMatterFactorsPolynomialR N Y Yi)=
      quotientMatterFactorsPolynomialR N (φ∘Y) (φ∘Yi):=by
  unfold quotientMatterFactorsPolynomialR
  rw [quotient_matter_factors_map]
  simp [Function.comp_def]

theorem quotient_weyl_polynomial_R_map(φ:R→+*S)(N:ℕ):
    MvPolynomial.map φ (quotientWeylFactorsPolynomialR (R:=R) N)=
      quotientWeylFactorsPolynomialR (R:=S) N:=by
  unfold quotientWeylFactorsPolynomialR
  rw [quotient_weyl_factors_map]
  simp [Function.comp_def]

def quotientSaturationPolynomialR(N k:ℕ)(τ:R)(Y Yi:Fin 4→R):MvPolynomial (CoeffIndex N) R:=
  quotientMatterFactorsPolynomialR N Y Yi*quotientDeterminantPolynomialR N k τ Y Yi

theorem quotient_saturation_polynomial_R_map(φ:R→+*S)(N k:ℕ)(τ:R)(Y Yi:Fin 4→R):
    MvPolynomial.map φ (quotientSaturationPolynomialR N k τ Y Yi)=
      quotientSaturationPolynomialR N k (φ τ) (φ∘Y) (φ∘Yi):=by
  simp only [quotientSaturationPolynomialR,map_mul,quotient_matter_polynomial_R_map,quotient_determinant_polynomial_R_map]

def nonzeroWeightWeylBoundaryEquationsR(N k:ℕ)(τ:R)(Y Yi:Fin 4→R):
    WeylBoundaryEquation N→MvPolynomial (WeylBoundaryVariable N) R
  | some (some u)=>MvPolynomial.rename some (quotientRowPolynomialR k τ Y Yi u)
  | some none=>MvPolynomial.rename some (quotientWeylFactorsPolynomialR N)
  | none=>MvPolynomial.X none*MvPolynomial.rename some (quotientSaturationPolynomialR N k τ Y Yi)-1

theorem nonzero_weight_weyl_equations_R_map(φ:R→+*S)(N k:ℕ)(τ:R)(Y Yi:Fin 4→R)(i:WeylBoundaryEquation N):
    MvPolynomial.map φ (nonzeroWeightWeylBoundaryEquationsR N k τ Y Yi i)=
      nonzeroWeightWeylBoundaryEquationsR N k (φ τ) (φ∘Y) (φ∘Yi) i:=by
  rcases i with (_|i)
  · simp only [nonzeroWeightWeylBoundaryEquationsR,map_sub,map_mul,map_one,MvPolynomial.map_X,
      MvPolynomial.map_rename,quotient_saturation_polynomial_R_map]
  · rcases i with (_|u)
    · simp only [nonzeroWeightWeylBoundaryEquationsR,MvPolynomial.map_rename,quotient_weyl_polynomial_R_map]
    · simp only [nonzeroWeightWeylBoundaryEquationsR,MvPolynomial.map_rename,quotient_row_polynomial_R_map]

theorem nonzero_weight_weyl_equations_R_complex(N k:ℕ)(τ:ℂ)(Y:Flavors)(i:WeylBoundaryEquation N):
    nonzeroWeightWeylBoundaryEquationsR N k τ Y (fun a=>(Y a)⁻¹) i=
      nonzeroWeightWeylBoundaryEquations N k τ Y i:=by
  rcases i with (_|i)
  · rfl
  · rcases i with (_|u)
    · rfl
    · cases u <;> rfl

#print axioms nonzero_weight_weyl_equations_R_map
#print axioms nonzero_weight_weyl_equations_R_complex
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
