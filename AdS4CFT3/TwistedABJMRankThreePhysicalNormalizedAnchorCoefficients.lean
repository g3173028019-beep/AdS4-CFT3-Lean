import AdS4CFT3.TwistedABJMRankThreeNormalizedCoefficientReconstruction
/-! # True rank-three repeated-anchor coefficient reduction

At any actual matter-regular N=3,k=τ=1 quotient zero
with a duplicate gauge root, select the repeated pair
and its singleton complement. The genuine Cartan
conservation equation fixes t=s3. The original regular
row fixes a=D/M. Both normalized characteristic
remainders vanish with full multiplicity, hence the
seven-equation candidate exists, and its reconstructed
six coefficients are EXACTLY the original coefficient
point. This keeps the actual quotient determinant
available after normalization, including simultaneous
repetition of both gauge nodes. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial

theorem actual_rank_three_lower_normalized_coefficients
    {Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)(z:CoeffPoint 3)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows 1 1 Y (coefficientMap z)=0)(L:¬Function.Injective (lowerTuple z)):
    ∃s1 s2 s3 v:ℂ,
      (∀i:Fin 7,twoRemainderEquationValues false Y s1 s2 s3 v i=0)∧
      normalizedCertificateCoefficients false Y s1 s2 s3 v=coefficientMap z:=by
  unfold Function.Injective at L
  push_neg at L
  obtain ⟨i,j,Eq,ne⟩:=L
  obtain ⟨h,H⟩:=rank_three_pair_complement_singleton ne
  let a:=lowerTuple z i
  let t:=lowerTuple z h/a
  let r:=fun v:Fin 3=>upperTuple z v/a
  let s1:=ratioSymmOne r
  let s2:=ratioSymmTwo r
  let s3:=ratioSymmThree r
  have na:a≠0:=R.1 i
  have D:RankThreeRepeatedLowerReduced Y 1 1 t r:=actual_rank_three_repeated_lower_reduced ny B z R Q ne Eq H
  have T:t=s3:=by
    have C:=D.cartan
    simp [Fin.prod_univ_three] at C
    exact C
  obtain ⟨F1,F2⟩:=cubic_scaled_matter_products_nonzero ny one_ne_zero (r:=r)
    (fun i=>by simpa using D.firstRegular i)
  obtain ⟨G1,G2⟩:=cubic_scaled_matter_products_nonzero ny D.tNonzero D.secondRegular
  have One:=cubic_scaled_products_one Y s1 s2 s3
  change cubicScaledMatterNumerator Y s1 s2 s3 1≠0 at F1
  change cubicScaledMatterDenominator Y s1 s2 s3 1≠0 at F2
  rw [One.1] at F1
  rw [One.2] at F2
  rw [T] at G1 G2
  have U:=actual_rank_three_repeated_lower_full_normalized_remainder ny B z R Q ne Eq H
  change rankThreePureWeylUpperPolynomial Y 1 1 t s1 s2 s3%ₘrankThreeSymmetricCubic s1 s2 s3=0 at U
  rw [T] at U
  have A:=actual_rank_three_repeated_lower_side_remainder_zero ny B z R Q ne Eq H
  change rankThreeRepeatedLowerSidePolynomial Y 1 s1 s2 s3%ₘrepeatedRatioCubic t=0 at A
  rw [T] at A
  have nt:s3≠0:=by rw [←T];exact D.tNonzero
  have C:RankThreeLevelOneLowerBothRemainders Y s1 s2 s3:=
    ⟨nt,F1,F2,G1,G2,U,A⟩
  obtain ⟨v,V⟩:=(lower_two_remainder_candidate_iff_values Y s1 s2 s3).mp C
  have Sat:=((two_remainder_equations_iff false Y s1 s2 s3 v).mp V).2.2
  have Scale:=normalized_certificate_scale_is_ratio false Y s1 s2 s3 v Sat
  rw [cert_lower_matter_num,cert_lower_matter_den,One.1,One.2] at Scale
  have Row:= (zero_quotient_recovers_original ny B z R Q).1 i
  change a^1*rankThreeRatioMatterProduct Y r=1 at Row
  rw [rank_three_ratio_matter_product_symmetric,pow_one] at Row
  change a*(cubicMatterNumerator Y s1 s2 s3/cubicMatterDenominator Y s1 s2 s3)=1 at Row
  rw [←mul_div_assoc] at Row
  have E:a=(cubicMatterDenominator Y s1 s2 s3)/(cubicMatterNumerator Y s1 s2 s3):=by
    apply (eq_div_iff F1).mpr
    simpa only [one_mul] using (div_eq_iff F2).mp Row
  have Hscale:normalizedCertificateScale false Y s1 s2 s3 v=a:=Scale.trans E.symm
  have Yv(j:Fin 3):upperTuple z j=a*r j:=by unfold r;field_simp [na]
  have Xh:lowerTuple z h=a*s3:=by rw [←T];unfold t;field_simp [na]
  have P:=rank_three_repeated_characteristic_coefficients ne H (rfl:lowerTuple z i=a) Eq.symm Xh
  have Q':lowerCoefficients (N:=3) (characteristic (upperTuple z))=
      rankThreeScaledSymmetricCoefficients a s1 s2 s3:=by
    rw [show upperTuple z=fun j=>a*r j from funext Yv]
    exact rank_three_scaled_characteristic_coefficients a r
  refine ⟨s1,s2,s3,v,V,?_⟩
  unfold normalizedCertificateCoefficients coefficientMap
  rw [Hscale,P,Q']
  rfl

theorem actual_rank_three_upper_normalized_coefficients
    {Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)(z:CoeffPoint 3)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows 1 1 Y (coefficientMap z)=0)(L:¬Function.Injective (upperTuple z)):
    ∃s1 s2 s3 v:ℂ,
      (∀i:Fin 7,twoRemainderEquationValues true Y s1 s2 s3 v i=0)∧
      normalizedCertificateCoefficients true Y s1 s2 s3 v=coefficientMap z:=by
  unfold Function.Injective at L
  push_neg at L
  obtain ⟨i,j,Eq,ne⟩:=L
  obtain ⟨h,H⟩:=rank_three_pair_complement_singleton ne
  let a:=upperTuple z i
  let t:=upperTuple z h/a
  let r:=fun v:Fin 3=>lowerTuple z v/a
  let s1:=ratioSymmOne r
  let s2:=ratioSymmTwo r
  let s3:=ratioSymmThree r
  have na:a≠0:=R.2.1 i
  have D:RankThreeRepeatedUpperReduced Y 1 1 t r:=actual_rank_three_repeated_upper_reduced ny B one_ne_zero z R Q ne Eq H
  have T:t=s3:=by
    have C:=D.cartan
    simp [Fin.prod_univ_three] at C
    exact C
  obtain ⟨F1,F2⟩:=cubic_inverse_scaled_matter_products_nonzero ny D.rNonzero (t:=1)
    (fun i=>by simpa [one_div] using D.firstRegular i)
  obtain ⟨G1,G2⟩:=cubic_inverse_scaled_matter_products_nonzero ny D.rNonzero D.secondRegular
  have One:=cubic_inverse_scaled_products_one Y s1 s2 s3
  change cubicInverseScaledMatterNumerator Y s1 s2 s3 1≠0 at F1
  change cubicInverseScaledMatterDenominator Y s1 s2 s3 1≠0 at F2
  rw [One.1] at F1
  rw [One.2] at F2
  rw [T] at G1 G2
  have U:=actual_rank_three_repeated_upper_full_normalized_remainder ny B one_ne_zero z R Q ne Eq H
  change rankThreePureWeylLowerPolynomial Y 1 1 t s1 s2 s3%ₘrankThreeSymmetricCubic s1 s2 s3=0 at U
  rw [T] at U
  have A:=actual_rank_three_repeated_upper_side_remainder_zero ny B z R Q ne Eq H
  change rankThreeRepeatedUpperSidePolynomial Y 1 s1 s2 s3%ₘrepeatedRatioCubic t=0 at A
  rw [T] at A
  have nt:s3≠0:=by rw [←T];exact D.tNonzero
  have C:RankThreeLevelOneUpperBothRemainders Y s1 s2 s3:=
    ⟨nt,F1,F2,G1,G2,U,A⟩
  obtain ⟨v,V⟩:=(upper_two_remainder_candidate_iff_values Y s1 s2 s3).mp C
  have Sat:=((two_remainder_equations_iff true Y s1 s2 s3 v).mp V).2.2
  have Scale:=normalized_certificate_scale_is_ratio true Y s1 s2 s3 v Sat
  rw [cert_upper_matter_num,cert_upper_matter_den,One.1,One.2] at Scale
  have Row:= (zero_quotient_recovers_original ny B z R Q).2 i
  change 1*(a^1*∏j:Fin 3,matter Y (a/lowerTuple z j))=1 at Row
  have ER(j:Fin 3):a/lowerTuple z j=(r j)⁻¹:=by unfold r;rw [inv_div]
  simp only [one_mul,pow_one,ER] at Row
  rw [←show (∏j:Fin 3,matter Y (1/r j))=∏j:Fin 3,matter Y (r j)⁻¹ from by simp [one_div],
    rank_three_inverse_scaled_matter_product_actual Y r D.rNonzero 1] at Row
  unfold cubicInverseScaledMatterProduct at Row
  rw [One.1,One.2,←mul_div_assoc] at Row
  have E:a=(cubicInverseMatterDenominator Y s1 s2 s3)/(cubicInverseMatterNumerator Y s1 s2 s3):=by
    apply (eq_div_iff F1).mpr
    simpa only [one_mul] using (div_eq_iff F2).mp Row
  have Hscale:normalizedCertificateScale true Y s1 s2 s3 v=a:=Scale.trans E.symm
  have Xv(j:Fin 3):lowerTuple z j=a*r j:=by unfold r;field_simp [na]
  have Yh:upperTuple z h=a*s3:=by rw [←T];unfold t;field_simp [na]
  have P:=rank_three_repeated_characteristic_coefficients ne H (rfl:upperTuple z i=a) Eq.symm Yh
  have Q':lowerCoefficients (N:=3) (characteristic (lowerTuple z))=
      rankThreeScaledSymmetricCoefficients a s1 s2 s3:=by
    rw [show lowerTuple z=fun j=>a*r j from funext Xv]
    exact rank_three_scaled_characteristic_coefficients a r
  refine ⟨s1,s2,s3,v,V,?_⟩
  unfold normalizedCertificateCoefficients coefficientMap
  rw [Hscale,P,Q']
  rfl

#print axioms actual_rank_three_lower_normalized_coefficients
#print axioms actual_rank_three_upper_normalized_coefficients
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
