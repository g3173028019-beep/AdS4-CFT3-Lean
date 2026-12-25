import AdS4CFT3.TwistedABJMRankThreeTwoRemainderPolynomialSystem
/-! # Common zeros of the seven equations correspond exactly to pure-Weyl quotient zeros

Each saturation coordinate is the inverse of the total
matter-divisor product. Thus not merely every true candidate
gives a polynomial common zero: every polynomial common zero
reconstructs a matter-regular actual quotient configuration,
with the full repeated characteristic multiplicities. We
keep the quotient Jacobian separate. A matter-regular
Weyl-degenerate quotient zero of zero quotient determinant
does not contribute to genus at least two; emptiness of these
stronger algebraic systems is sufficient, not necessary,
for exclusion of nonzero-weight Weyl boundaries. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Polynomial Finset

theorem cert_singular_product_nonzero_iff(upper:Bool)(Y:Flavors)(s1 s2 s3:ℂ):
    certSingularProduct upper Y s1 s2 s3≠0↔s3≠0∧
      certMatterNum upper Y s1 s2 s3 1≠0∧certMatterDen upper Y s1 s2 s3 1≠0∧
      certMatterNum upper Y s1 s2 s3 s3≠0∧certMatterDen upper Y s1 s2 s3 s3≠0:=by
  unfold certSingularProduct
  constructor
  · intro H
    have H4:=left_ne_zero_of_mul H
    have H3:=left_ne_zero_of_mul H4
    have H2:=left_ne_zero_of_mul H3
    exact ⟨left_ne_zero_of_mul H2,right_ne_zero_of_mul H2,right_ne_zero_of_mul H3,
      right_ne_zero_of_mul H4,right_ne_zero_of_mul H⟩
  · rintro ⟨a,b,c,d,e⟩
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero a b) c) d) e

theorem lower_two_remainder_candidate_iff_values(Y:Flavors)(s1 s2 s3:ℂ):
    RankThreeLevelOneLowerBothRemainders Y s1 s2 s3↔
      (∃v:ℂ,∀i:Fin 7,twoRemainderEquationValues false Y s1 s2 s3 v i=0):=by
  have E:=cubic_scaled_products_one Y s1 s2 s3
  simp only [two_remainder_equations_iff,cert_lower_reduced_actual,cert_repeated_side_actual_lower]
  constructor
  · intro H
    have F:certSingularProduct false Y s1 s2 s3≠0:=by
      rw [cert_singular_product_nonzero_iff]
      simp only [cert_lower_matter_num,cert_lower_matter_den,E.1,E.2]
      exact ⟨H.nonzeroThird,H.firstNumeratorNonzero,H.firstDenominatorNonzero,
        H.secondNumeratorNonzero,H.secondDenominatorNonzero⟩
    exact ⟨(certSingularProduct false Y s1 s2 s3)⁻¹,H.oppositeRemainder,H.repeatedRemainder,inv_mul_cancel₀ F⟩
  · rintro ⟨v,P,Q,V⟩
    have F:certSingularProduct false Y s1 s2 s3≠0:=by intro h;rw [h,mul_zero] at V;exact zero_ne_one V
    rw [cert_singular_product_nonzero_iff] at F
    simp only [cert_lower_matter_num,cert_lower_matter_den,E.1,E.2] at F
    exact ⟨F.1,F.2.1,F.2.2.1,F.2.2.2.1,F.2.2.2.2,P,Q⟩

theorem upper_two_remainder_candidate_iff_values(Y:Flavors)(s1 s2 s3:ℂ):
    RankThreeLevelOneUpperBothRemainders Y s1 s2 s3↔
      (∃v:ℂ,∀i:Fin 7,twoRemainderEquationValues true Y s1 s2 s3 v i=0):=by
  have E:=cubic_inverse_scaled_products_one Y s1 s2 s3
  simp only [two_remainder_equations_iff,cert_upper_reduced_actual,cert_repeated_side_actual_upper]
  constructor
  · intro H
    have F:certSingularProduct true Y s1 s2 s3≠0:=by
      rw [cert_singular_product_nonzero_iff]
      simp only [cert_upper_matter_num,cert_upper_matter_den,E.1,E.2]
      exact ⟨H.nonzeroThird,H.firstNumeratorNonzero,H.firstDenominatorNonzero,
        H.secondNumeratorNonzero,H.secondDenominatorNonzero⟩
    exact ⟨(certSingularProduct true Y s1 s2 s3)⁻¹,H.oppositeRemainder,H.repeatedRemainder,inv_mul_cancel₀ F⟩
  · rintro ⟨v,P,Q,V⟩
    have F:certSingularProduct true Y s1 s2 s3≠0:=by intro h;rw [h,mul_zero] at V;exact zero_ne_one V
    rw [cert_singular_product_nonzero_iff] at F
    simp only [cert_upper_matter_num,cert_upper_matter_den,E.1,E.2] at F
    exact ⟨F.1,F.2.1,F.2.2.1,F.2.2.2.1,F.2.2.2.2,P,Q⟩

theorem lower_two_remainder_candidate_iff_polynomial_zero(Y:Flavors):
    (∃s1 s2 s3:ℂ,RankThreeLevelOneLowerBothRemainders Y s1 s2 s3)↔
    (∃v:Fin 4→ℂ,∀i:Fin 7,MvPolynomial.eval v (rankThreeTwoRemainderPolynomials false Y i)=0):=by
  constructor
  · rintro ⟨s1,s2,s3,H⟩
    obtain ⟨u,U⟩:=(lower_two_remainder_candidate_iff_values Y s1 s2 s3).mp H
    refine ⟨![s1,s2,s3,u],?_⟩
    intro i
    rw [rank_three_two_remainder_eval]
    exact U i
  · rintro ⟨v,V⟩
    refine ⟨v 0,v 1,v 2,(lower_two_remainder_candidate_iff_values Y _ _ _).mpr ⟨v 3,?_⟩⟩
    intro i
    simpa only [rank_three_two_remainder_eval] using V i

theorem upper_two_remainder_candidate_iff_polynomial_zero(Y:Flavors):
    (∃s1 s2 s3:ℂ,RankThreeLevelOneUpperBothRemainders Y s1 s2 s3)↔
    (∃v:Fin 4→ℂ,∀i:Fin 7,MvPolynomial.eval v (rankThreeTwoRemainderPolynomials true Y i)=0):=by
  constructor
  · rintro ⟨s1,s2,s3,H⟩
    obtain ⟨u,U⟩:=(upper_two_remainder_candidate_iff_values Y s1 s2 s3).mp H
    refine ⟨![s1,s2,s3,u],?_⟩
    intro i
    rw [rank_three_two_remainder_eval]
    exact U i
  · rintro ⟨v,V⟩
    refine ⟨v 0,v 1,v 2,(upper_two_remainder_candidate_iff_values Y _ _ _).mpr ⟨v 3,?_⟩⟩
    intro i
    simpa only [rank_three_two_remainder_eval] using V i

theorem actual_level_one_pureWeyl_quotient_equiv_polynomial_zero
    {Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y):
    (∃z:CoeffPoint 3,configurationRegular Y (lowerTuple z) (upperTuple z)∧
      quotientRows 1 1 Y (coefficientMap z)=0∧
      (¬Function.Injective (lowerTuple z)∨¬Function.Injective (upperTuple z)))↔
    (∃upper:Bool,∃v:Fin 4→ℂ,∀i:Fin 7,MvPolynomial.eval v (rankThreeTwoRemainderPolynomials upper Y i)=0):=by
  rw [level_one_actual_pureWeyl_quotient_equiv_symmetric_two_remainders ny B,
    lower_two_remainder_candidate_iff_polynomial_zero,upper_two_remainder_candidate_iff_polynomial_zero]
  constructor
  · rintro (⟨v,V⟩|⟨v,V⟩)
    · exact ⟨false,v,V⟩
    · exact ⟨true,v,V⟩
  · rintro ⟨upper,v,V⟩
    cases upper
    · exact Or.inl ⟨v,V⟩
    · exact Or.inr ⟨v,V⟩

theorem level_one_pureWeyl_excluded_of_two_remainder_identities
    {Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)
    (A:Bool→Fin 7→PureWeylCertificatePolynomial)
    (I:∀upper,∑i:Fin 7,A upper i*rankThreeTwoRemainderPolynomials upper Y i=1):
    pureWeylBoundaryExcludedAtRank 3 1 1 Y:=by
  intro z R Q _
  by_contra H
  have H' : ¬Function.Injective (lowerTuple z)∨¬Function.Injective (upperTuple z):=by
    by_cases L:Function.Injective (lowerTuple z)
    · exact Or.inr (fun U=>H ⟨L,U⟩)
    · exact Or.inl L
  obtain ⟨upper,v,V⟩:=(actual_level_one_pureWeyl_quotient_equiv_polynomial_zero ny B).mp ⟨z,R,Q,H'⟩
  have E:=congrArg (MvPolynomial.eval v) (I upper)
  simp only [map_sum,map_mul,V,mul_zero,sum_const_zero,map_one] at E
  exact zero_ne_one E

theorem level_one_full_index_continuous_of_two_remainder_identities
    (θ:PrincipalAnglePoint)(mem:θ∈levelOneResultantSafePrincipal)(I:integerIndependent θ.val)
    (A:Bool→Fin 7→PureWeylCertificatePolynomial)
    (H:∀upper,∑i:Fin 7,A upper i*rankThreeTwoRemainderPolynomials upper (phaseFugacity θ.val) i=1)
    (g:ℕ)(hg:2≤g)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    ContinuousAt (fun p:PrincipalAnglePoint=>originalActiveAllGenusIndex g n Bn 3 1 1
      (phaseFugacity_nonzero p.val) (phaseFugacity_balanced p.property)
      (principalHalfFugacity p.val)) θ:=
  level_one_resultant_safe_full_signed_index_continuous θ mem I
    (level_one_pureWeyl_excluded_of_two_remainder_identities (phaseFugacity_nonzero θ.val)
      (phaseFugacity_balanced θ.property) A H) g hg n Bn

#print axioms actual_level_one_pureWeyl_quotient_equiv_polynomial_zero
#print axioms level_one_full_index_continuous_of_two_remainder_identities
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
