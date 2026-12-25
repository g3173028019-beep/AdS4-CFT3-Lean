import AdS4CFT3.TwistedABJMRankThreePureWeylPolynomialPresentation
/-! # Polynomial identity certificate suffices for full physical index continuity

A cleared lower or upper rank-three level-one pure-Weyl
candidate yields an exact common zero of its six explicit
four-variable equations: the extra coordinate is the
inverse of the actual nonzero divisor product. All the
cubic multiplicities and the third-node row survive this
map. A finite polynomial identity Σ A_i F_i=1 for each
of the two actual systems therefore rules out all
matter-regular Weyl degenerations. Independently verified
chiral-resultant safety then provides complete signed
g≥2 active-index continuity. This is a sound interface to
future externally calculated Nullstellensatz witnesses;
no such pair of witnesses is asserted here. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial

theorem cert_lower_matter_num(Y:Flavors)(s1 s2 s3 t:ℂ):
    certMatterNum false Y s1 s2 s3 t=cubicScaledMatterNumerator Y s1 s2 s3 t:=rfl
theorem cert_lower_matter_den(Y:Flavors)(s1 s2 s3 t:ℂ):
    certMatterDen false Y s1 s2 s3 t=cubicScaledMatterDenominator Y s1 s2 s3 t:=rfl
theorem cert_upper_matter_num(Y:Flavors)(s1 s2 s3 t:ℂ):
    certMatterNum true Y s1 s2 s3 t=cubicInverseScaledMatterNumerator Y s1 s2 s3 t:=rfl
theorem cert_upper_matter_den(Y:Flavors)(s1 s2 s3 t:ℂ):
    certMatterDen true Y s1 s2 s3 t=cubicInverseScaledMatterDenominator Y s1 s2 s3 t:=rfl

theorem cert_lower_reduced_actual(Y:Flavors)(s1 s2 s3:ℂ):
    certReducedPolynomial false Y s1 s2 s3=rankThreePureWeylUpperPolynomial Y 1 1 s3 s1 s2 s3:=by
  have M:=cubic_scaled_products_one Y s1 s2 s3
  unfold certReducedPolynomial rankThreePureWeylUpperPolynomial
  rw [cert_lower_matter_num,cert_lower_matter_den,M.1,M.2]
  simp [certNumPolynomial,certDenPolynomial,homogeneousNumUpperPolynomial,homogeneousDenUpperPolynomial]

theorem cert_upper_reduced_actual(Y:Flavors)(s1 s2 s3:ℂ):
    certReducedPolynomial true Y s1 s2 s3=rankThreePureWeylLowerPolynomial Y 1 1 s3 s1 s2 s3:=by
  have M:=cubic_inverse_scaled_products_one Y s1 s2 s3
  unfold certReducedPolynomial rankThreePureWeylLowerPolynomial
  rw [cert_upper_matter_num,cert_upper_matter_den,M.1,M.2]
  simp [certNumPolynomial,certDenPolynomial,homogeneousNumLowerPolynomial,homogeneousDenLowerPolynomial]

theorem cert_derivative_actual_lower(Y:Flavors)(s1 s2 s3:ℂ):
    certDerivative s1 s2 s3 (Y 0)⁻¹ (Y 1)⁻¹ (Y 2) (Y 3)=lowerPureWeylDerivativePolynomial Y s1 s2 s3:=by
  unfold certDerivative lowerPureWeylDerivativePolynomial cubicFourSlopeCleared certLetter certSlopeNumerator
    cubicLetterProduct cubicLetterSlopeNumerator
  simp

theorem cert_derivative_actual_upper(Y:Flavors)(s1 s2 s3:ℂ):
    certDerivative s1 s2 s3 (Y 0) (Y 1) (Y 2)⁻¹ (Y 3)⁻¹=upperPureWeylDerivativePolynomial Y s1 s2 s3:=by
  unfold certDerivative upperPureWeylDerivativePolynomial cubicFourSlopeCleared certLetter certSlopeNumerator
    cubicLetterProduct cubicLetterSlopeNumerator
  simp

theorem actual_lower_cleared_candidate_has_polynomial_zero
    {Y:Flavors}{s1 s2 s3:ℂ}(H:RankThreeLevelOneLowerClearedCandidate Y s1 s2 s3):
    ∃v:Fin 4→ℂ,∀j:Fin 6,
      (MvPolynomial.eval v) (rankThreePureWeylCertificatePolynomials false Y j)=0:=by
  let f:=certSingularProduct false Y s1 s2 s3
  have E:=cubic_scaled_products_one Y s1 s2 s3
  have F:f≠0:=by
    unfold f certSingularProduct
    simp only [cert_lower_matter_num,cert_lower_matter_den,E.1,E.2]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero H.nonzeroThird H.firstNumeratorNonzero)
      H.firstDenominatorNonzero) H.secondNumeratorNonzero) H.secondDenominatorNonzero
  let v:Fin 4→ℂ:=![s1,s2,s3,f⁻¹]
  refine ⟨v,?_⟩
  intro j
  rw [rank_three_certificate_eval]
  change pureWeylCertificateEquationValues false Y (pureWeylLetterCoefficients false Y) s1 s2 s3 f⁻¹ j=0
  fin_cases j
  · change certDerivative s1 s2 s3 (Y 0)⁻¹ (Y 1)⁻¹ (Y 2) (Y 3)=0
    rw [cert_derivative_actual_lower]
    exact H.derivativePolynomial
  · change s3*certMatterNum false Y s1 s2 s3 s3*certMatterDen false Y s1 s2 s3 1-
      certMatterNum false Y s1 s2 s3 1*certMatterDen false Y s1 s2 s3 s3=0
    simp only [cert_lower_matter_num,cert_lower_matter_den,E.1,E.2]
    exact H.singletonPolynomial
  · change (certReducedPolynomial false Y s1 s2 s3%ₘcertCubic s1 s2 s3).coeff 0=0
    rw [cert_lower_reduced_actual]
    change (rankThreePureWeylUpperPolynomial Y 1 1 s3 s1 s2 s3%ₘrankThreeSymmetricCubic s1 s2 s3).coeff 0=0
    rw [H.remainder,coeff_zero]
  · change (certReducedPolynomial false Y s1 s2 s3%ₘcertCubic s1 s2 s3).coeff 1=0
    rw [cert_lower_reduced_actual]
    change (rankThreePureWeylUpperPolynomial Y 1 1 s3 s1 s2 s3%ₘrankThreeSymmetricCubic s1 s2 s3).coeff 1=0
    rw [H.remainder,coeff_zero]
  · change (certReducedPolynomial false Y s1 s2 s3%ₘcertCubic s1 s2 s3).coeff 2=0
    rw [cert_lower_reduced_actual]
    change (rankThreePureWeylUpperPolynomial Y 1 1 s3 s1 s2 s3%ₘrankThreeSymmetricCubic s1 s2 s3).coeff 2=0
    rw [H.remainder,coeff_zero]
  · change f⁻¹*f-1=0
    rw [inv_mul_cancel₀ F,sub_self]

theorem actual_upper_cleared_candidate_has_polynomial_zero
    {Y:Flavors}{s1 s2 s3:ℂ}(H:RankThreeLevelOneUpperClearedCandidate Y s1 s2 s3):
    ∃v:Fin 4→ℂ,∀j:Fin 6,
      (MvPolynomial.eval v) (rankThreePureWeylCertificatePolynomials true Y j)=0:=by
  let f:=certSingularProduct true Y s1 s2 s3
  have E:=cubic_inverse_scaled_products_one Y s1 s2 s3
  have F:f≠0:=by
    unfold f certSingularProduct
    simp only [cert_upper_matter_num,cert_upper_matter_den,E.1,E.2]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero H.nonzeroThird H.firstNumeratorNonzero)
      H.firstDenominatorNonzero) H.secondNumeratorNonzero) H.secondDenominatorNonzero
  let v:Fin 4→ℂ:=![s1,s2,s3,f⁻¹]
  refine ⟨v,?_⟩
  intro j
  rw [rank_three_certificate_eval]
  change pureWeylCertificateEquationValues true Y (pureWeylLetterCoefficients true Y) s1 s2 s3 f⁻¹ j=0
  fin_cases j
  · change certDerivative s1 s2 s3 (Y 0) (Y 1) (Y 2)⁻¹ (Y 3)⁻¹=0
    rw [cert_derivative_actual_upper]
    exact H.derivativePolynomial
  · change s3*certMatterNum true Y s1 s2 s3 s3*certMatterDen true Y s1 s2 s3 1-
      certMatterNum true Y s1 s2 s3 1*certMatterDen true Y s1 s2 s3 s3=0
    simp only [cert_upper_matter_num,cert_upper_matter_den,E.1,E.2]
    exact H.singletonPolynomial
  · change (certReducedPolynomial true Y s1 s2 s3%ₘcertCubic s1 s2 s3).coeff 0=0
    rw [cert_upper_reduced_actual]
    change (rankThreePureWeylLowerPolynomial Y 1 1 s3 s1 s2 s3%ₘrankThreeSymmetricCubic s1 s2 s3).coeff 0=0
    rw [H.remainder,coeff_zero]
  · change (certReducedPolynomial true Y s1 s2 s3%ₘcertCubic s1 s2 s3).coeff 1=0
    rw [cert_upper_reduced_actual]
    change (rankThreePureWeylLowerPolynomial Y 1 1 s3 s1 s2 s3%ₘrankThreeSymmetricCubic s1 s2 s3).coeff 1=0
    rw [H.remainder,coeff_zero]
  · change (certReducedPolynomial true Y s1 s2 s3%ₘcertCubic s1 s2 s3).coeff 2=0
    rw [cert_upper_reduced_actual]
    change (rankThreePureWeylLowerPolynomial Y 1 1 s3 s1 s2 s3%ₘrankThreeSymmetricCubic s1 s2 s3).coeff 2=0
    rw [H.remainder,coeff_zero]
  · change f⁻¹*f-1=0
    rw [inv_mul_cancel₀ F,sub_self]

theorem rank_three_certificate_identity_excludes_common_zero
    (upper:Bool)(Y:Flavors)(A:Fin 6→PureWeylCertificatePolynomial)
    (C:∑i:Fin 6,A i*rankThreePureWeylCertificatePolynomials upper Y i=1)
    (v:Fin 4→ℂ):
    ¬(∀j:Fin 6,(MvPolynomial.eval v) (rankThreePureWeylCertificatePolynomials upper Y j)=0):=by
  intro H
  have E:=congrArg (MvPolynomial.eval v) C
  simp only [map_sum,map_mul,H,mul_zero,sum_const_zero,map_one] at E
  exact zero_ne_one E

theorem level_one_pureWeyl_from_polynomial_identity_certificates
    {Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)
    (A C:Fin 6→PureWeylCertificatePolynomial)
    (AL:∑i:Fin 6,A i*rankThreePureWeylCertificatePolynomials false Y i=1)
    (CU:∑i:Fin 6,C i*rankThreePureWeylCertificatePolynomials true Y i=1):
    pureWeylBoundaryExcludedAtRank 3 1 1 Y:=by
  apply level_one_cleared_pureWeyl_emptiness_sufficient ny B
  · intro s1 s2 s3 H
    obtain ⟨v,Z⟩:=actual_lower_cleared_candidate_has_polynomial_zero H
    exact rank_three_certificate_identity_excludes_common_zero false Y A AL v Z
  · intro s1 s2 s3 H
    obtain ⟨v,Z⟩:=actual_upper_cleared_candidate_has_polynomial_zero H
    exact rank_three_certificate_identity_excludes_common_zero true Y C CU v Z

theorem level_one_full_index_continuous_from_polynomial_identity_certificates
    (θ:PrincipalAnglePoint)(mem:θ∈levelOneResultantSafePrincipal)(I:integerIndependent θ.val)
    (A C:Fin 6→PureWeylCertificatePolynomial)
    (AL:∑i:Fin 6,A i*rankThreePureWeylCertificatePolynomials false (phaseFugacity θ.val) i=1)
    (CU:∑i:Fin 6,C i*rankThreePureWeylCertificatePolynomials true (phaseFugacity θ.val) i=1)
    (g:ℕ)(hg:2≤g)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    ContinuousAt (fun p:PrincipalAnglePoint=>originalActiveAllGenusIndex g n Bn 3 1 1
      (phaseFugacity_nonzero p.val) (phaseFugacity_balanced p.property)
      (principalHalfFugacity p.val)) θ:=
  level_one_resultant_safe_full_signed_index_continuous θ mem I
    (level_one_pureWeyl_from_polynomial_identity_certificates (phaseFugacity_nonzero θ.val)
      (phaseFugacity_balanced θ.property) A C AL CU) g hg n Bn

#print axioms level_one_pureWeyl_from_polynomial_identity_certificates
#print axioms level_one_full_index_continuous_from_polynomial_identity_certificates
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
