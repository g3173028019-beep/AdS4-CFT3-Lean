import AdS4CFT3.TwistedABJMRankThreeReducedNonzeroWeightPolynomials
/-! # Exact realization of the smaller nonzero-weight rank-three system

The previously checked two-remainder existence theorem
realized a quotient zero but did not retain the precise
six coefficients needed to test its actual determinant.
Here the normalization is preserved through reconstruction:
realize the opposite cubic with multiplicities, scale by
the saturated ratio a, and recover the entire coefficient
vector. This gives the converse for the eight equations
with the reciprocal of the real quotient Jacobian and
closes the reduced nonzero-weight ideal criterion, rather
than excluding harmless zero-weight repeated roots. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
variable {Y:Flavors}

theorem rank_three_lower_normalized_preserved_realization
    (ny:∀a,Y a≠0)(B:balanced Y)(s1 s2 s3 v:ℂ)
    (E:∀i:Fin 7,twoRemainderEquationValues false Y s1 s2 s3 v i=0):
    ∃z:CoeffPoint 3,configurationRegular Y (lowerTuple z) (upperTuple z)∧
      quotientRows 1 1 Y (coefficientMap z)=0∧¬Function.Injective (lowerTuple z)∧
      coefficientMap z=normalizedCertificateCoefficients false Y s1 s2 s3 v:=by
  have H:RankThreeLevelOneLowerBothRemainders Y s1 s2 s3:=
    (lower_two_remainder_candidate_iff_values Y _ _ _).mpr ⟨v,E⟩
  obtain ⟨r,E1,E2,E3⟩:=rank_three_symmetric_cubic_realization s1 s2 s3
  have H':RankThreeLevelOneLowerBothRemainders Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r):=by
    rwa [E1,E2,E3]
  let M:=cubicMatterNumerator Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
  let D:=cubicMatterDenominator Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
  let t:=ratioSymmThree r
  let w:=repeatedNormalizedTuple t
  let a:=D/M
  let x:=fun i:Fin 3=>a*w i
  let y:=fun j:Fin 3=>a*r j
  have nM:M≠0:=H'.firstNumeratorNonzero
  have nD:D≠0:=H'.firstDenominatorNonzero
  have na:a≠0:=div_ne_zero nD nM
  have A:a^1*M=D:=by rw [pow_one];exact div_mul_cancel₀ D nM
  have Cw:characteristic w=repeatedRatioCubic t:=repeated_normalized_tuple_characteristic t
  have Cr:characteristic r=rankThreeSymmetricCubic (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r):=
    rank_three_characteristic_symmetric_cubic r
  let Pr:=rankThreeRepeatedLowerSidePolynomial Y 1 (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
  let Po:=rankThreePureWeylUpperPolynomial Y 1 1 t (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
  have Dr:repeatedRatioCubic t∣Pr:=(modByMonic_eq_zero_iff_dvd (repeatedRatioCubic_monic t)).mp H'.repeatedRemainder
  have Do:characteristic r∣Po:=by
    apply (modByMonic_eq_zero_iff_dvd (characteristic_monic r)).mp
    rw [Cr];exact H'.oppositeRemainder
  have L:characteristic x∣lowerRowPolynomial 1 Y y:=by
    apply scaled_full_divisibility_converse na nM _ _ (repeatedRatioCubic t) Pr
    · rw [rank_three_scaled_characteristic_comp w x (fun _=>rfl),Cw]
    · exact rank_three_scaled_repeated_lower_side_polynomial (fun _=>rfl) A
    · exact Dr
  have U:characteristic y∣upperRowPolynomial 1 1 Y x:=by
    apply scaled_full_divisibility_converse na nM _ _ (characteristic r) Po
    · exact rank_three_scaled_characteristic_comp r y (fun _=>rfl)
    · have X:x 0=a:=by simp [x,w,repeatedNormalizedTuple]
      have J:x 1=a:=by simp [x,w,repeatedNormalizedTuple]
      have T:x 2=a*t:=rfl
      exact rank_three_repeated_lower_scaled_upper_polynomial (by decide: (0:Fin 3)≠1)
        (by decide:(univ\{(0:Fin 3),1}:Finset (Fin 3))={2}) X J T A
    · exact Do
  let z:CoeffPoint 3:=joinTuples x y
  refine ⟨z,configuration_regular_common_nonzero_scale na (lower_both_remainders_normalized_regular H'),
    actual_full_original_divisibility_implies_quotient_zero ny B z L U,?_,?_⟩
  · intro inj;exact (by decide:(0:Fin 3)≠1) (inj rfl)
  · have Sat:=((two_remainder_equations_iff false Y s1 s2 s3 v).mp E).2.2
    have Scale:=normalized_certificate_scale_is_ratio false Y s1 s2 s3 v Sat
    have O:=cubic_scaled_products_one Y s1 s2 s3
    rw [cert_lower_matter_num,cert_lower_matter_den,O.1,O.2] at Scale
    have Sa:normalizedCertificateScale false Y s1 s2 s3 v=a:=by
      rw [Scale];unfold a D M; rw [E1,E2,E3]
    change joinTuples (lowerCoefficients (characteristic x)) (lowerCoefficients (characteristic y))=_
    have X:=rank_three_repeated_tuple_coefficients a t
    have Z:=rank_three_scaled_characteristic_coefficients a r
    change lowerCoefficients (characteristic x)=_ at X
    change lowerCoefficients (characteristic y)=_ at Z
    rw [X,Z]
    unfold normalizedCertificateCoefficients
    rw [Sa]
    simp only [t,E1,E2,E3,Bool.false_eq_true,if_false]

set_option maxHeartbeats 800000 in
theorem rank_three_upper_normalized_preserved_realization
    (ny:∀a,Y a≠0)(B:balanced Y)(s1 s2 s3 v:ℂ)
    (E:∀i:Fin 7,twoRemainderEquationValues true Y s1 s2 s3 v i=0):
    ∃z:CoeffPoint 3,configurationRegular Y (lowerTuple z) (upperTuple z)∧
      quotientRows 1 1 Y (coefficientMap z)=0∧¬Function.Injective (upperTuple z)∧
      coefficientMap z=normalizedCertificateCoefficients true Y s1 s2 s3 v:=by
  have H:RankThreeLevelOneUpperBothRemainders Y s1 s2 s3:=
    (upper_two_remainder_candidate_iff_values Y _ _ _).mpr ⟨v,E⟩
  obtain ⟨r,E1,E2,E3⟩:=rank_three_symmetric_cubic_realization s1 s2 s3
  have H':RankThreeLevelOneUpperBothRemainders Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r):=by
    rwa [E1,E2,E3]
  let M:=cubicInverseMatterNumerator Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
  let D:=cubicInverseMatterDenominator Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
  let t:=ratioSymmThree r
  let w:=repeatedNormalizedTuple t
  let a:=D/M
  let x:=fun i:Fin 3=>a*r i
  let y:=fun j:Fin 3=>a*w j
  have nM:M≠0:=H'.firstNumeratorNonzero
  have nD:D≠0:=H'.firstDenominatorNonzero
  have na:a≠0:=div_ne_zero nD nM
  have A:1*a^1*M=D:=by rw [one_mul,pow_one];exact div_mul_cancel₀ D nM
  have Cw:characteristic w=repeatedRatioCubic t:=repeated_normalized_tuple_characteristic t
  have Cr:characteristic r=rankThreeSymmetricCubic (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r):=
    rank_three_characteristic_symmetric_cubic r
  let Pr:=rankThreeRepeatedUpperSidePolynomial Y 1 (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
  let Po:=rankThreePureWeylLowerPolynomial Y 1 1 t (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
  have Dr:repeatedRatioCubic t∣Pr:=(modByMonic_eq_zero_iff_dvd (repeatedRatioCubic_monic t)).mp H'.repeatedRemainder
  have Do:characteristic r∣Po:=by
    apply (modByMonic_eq_zero_iff_dvd (characteristic_monic r)).mp
    rw [Cr];exact H'.oppositeRemainder
  have L:characteristic x∣lowerRowPolynomial 1 Y y:=by
    apply scaled_full_divisibility_converse na nM _ _ (characteristic r) Po
    · exact rank_three_scaled_characteristic_comp r x (fun _=>rfl)
    · have X:y 0=a:=by simp [y,w,repeatedNormalizedTuple]
      have J:y 1=a:=by simp [y,w,repeatedNormalizedTuple]
      have T:y 2=a*t:=rfl
      have F:=rank_three_repeated_upper_scaled_lower_polynomial (Y:=Y) (by decide:(0:Fin 3)≠1)
          (by decide:(univ\{(0:Fin 3),1}:Finset (Fin 3))={2}) X J T A
      simp only [Po,rankThreePureWeylLowerPolynomial,one_mul]
      exact (by simpa only [one_mul] using F)
    · exact Do
  have U:characteristic y∣upperRowPolynomial 1 1 Y x:=by
    apply scaled_full_divisibility_converse na nM _ _ (repeatedRatioCubic t) Pr
    · rw [rank_three_scaled_characteristic_comp w y (fun _=>rfl),Cw]
    · exact rank_three_scaled_repeated_upper_side_polynomial (fun _=>rfl) A
    · exact Dr
  let z:CoeffPoint 3:=joinTuples x y
  refine ⟨z,configuration_regular_common_nonzero_scale na (upper_both_remainders_normalized_regular H'),
    actual_full_original_divisibility_implies_quotient_zero ny B z L U,?_,?_⟩
  · intro inj;exact (by decide:(0:Fin 3)≠1) (inj rfl)
  · have Sat:=((two_remainder_equations_iff true Y s1 s2 s3 v).mp E).2.2
    have Scale:=normalized_certificate_scale_is_ratio true Y s1 s2 s3 v Sat
    have O:=cubic_inverse_scaled_products_one Y s1 s2 s3
    rw [cert_upper_matter_num,cert_upper_matter_den,O.1,O.2] at Scale
    have Sa:normalizedCertificateScale true Y s1 s2 s3 v=a:=by
      rw [Scale];unfold a D M;rw [E1,E2,E3]
    change joinTuples (lowerCoefficients (characteristic x)) (lowerCoefficients (characteristic y))=_
    have X:=rank_three_scaled_characteristic_coefficients a r
    have Z:=rank_three_repeated_tuple_coefficients a t
    change lowerCoefficients (characteristic x)=_ at X
    change lowerCoefficients (characteristic y)=_ at Z
    rw [X,Z]
    unfold normalizedCertificateCoefficients
    rw [Sa]
    simp only [t,E1,E2,E3,if_true]

theorem actual_rank_three_nonzero_weight_reduced_zero_iff(ny:∀a,Y a≠0)(B:balanced Y):
    (∃z:CoeffPoint 3,configurationRegular Y (lowerTuple z) (upperTuple z)∧
      quotientRows 1 1 Y (coefficientMap z)=0∧
      (quotientJacobian 1 1 Y (coefficientMap z)).det≠0∧
      ¬(Function.Injective (lowerTuple z)∧Function.Injective (upperTuple z)))↔
    (∃upper:Bool,∃v:Fin 5→ℂ,∀j:RankThreeNonzeroWeightReducedEquation,
      MvPolynomial.eval v (rankThreeNonzeroWeightReducedEquations upper Y j)=0):=by
  constructor
  · rintro ⟨z,R,Q,D,W⟩
    exact actual_rank_three_nonzero_weight_pureWeyl_reduced_zero ny B z R Q D W
  · rintro ⟨upper,v,V⟩
    have E:∀i:Fin 7,twoRemainderEquationValues upper Y (v 0) (v 1) (v 2) (v 3) i=0:=by
      intro i;simpa only [rank_three_nonzero_weight_reduced_first_seven_eval] using V (.inl i)
    have D:(quotientJacobian 1 1 Y (normalizedCertificateCoefficients upper Y (v 0) (v 1) (v 2) (v 3))).det≠0:=by
      intro h
      have Q:=V (.inr ())
      rw [rank_three_nonzero_weight_reduced_det_equation_eval,h,mul_zero,zero_sub] at Q
      exact neg_ne_zero.mpr one_ne_zero Q
    cases upper
    · obtain ⟨z,R,Q,L,A⟩:=rank_three_lower_normalized_preserved_realization ny B _ _ _ _ E
      exact ⟨z,R,Q,by rw [A];exact D,fun h=>L h.1⟩
    · obtain ⟨z,R,Q,U,A⟩:=rank_three_upper_normalized_preserved_realization ny B _ _ _ _ E
      exact ⟨z,R,Q,by rw [A];exact D,fun h=>U h.2⟩

#print axioms rank_three_lower_normalized_preserved_realization
#print axioms rank_three_upper_normalized_preserved_realization
#print axioms actual_rank_three_nonzero_weight_reduced_zero_iff
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
