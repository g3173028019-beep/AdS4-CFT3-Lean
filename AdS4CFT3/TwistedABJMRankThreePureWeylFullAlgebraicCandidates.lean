import AdS4CFT3.TwistedABJMRankThreePureWeylLowerAlgebraicCertificate
import AdS4CFT3.TwistedABJMRankThreePureWeylUpperFullRemainder
/-! # Complete rank-three pure-Weyl branching test as two symmetric systems

For any matter-regular N=3,k=τ=1 quotient root having a
repeated coordinate at either node, its true original
multiplicity-preserving normalized cubic remainder vanishes.
Thus either the lower-repeat symmetric candidate system or
the upper-repeat inverse-argument symmetric candidate
system must have a solution in three complex coefficients.
All homogeneous matter numerator and denominator factors
are checked nonzero and the true singleton row and repeated
log-derivative equation retained. This covers even repeated
coordinates at both nodes, without replacing characteristic
divisibility by distinct-root evaluation. Algebraic
emptiness of both explicit systems is sufficient for the
previously conditional rank-three pure-Weyl exclusion;
emptiness is not assumed or yet established. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial

theorem rank_three_level_one_full_lower_candidate
    {Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)(z:CoeffPoint 3)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows 1 1 Y (coefficientMap z)=0)
    (L:¬Function.Injective (lowerTuple z)):
    ∃s1 s2 s3:ℂ,RankThreeLevelOneLowerPureWeylCandidate Y s1 s2 s3:=by
  unfold Function.Injective at L
  push_neg at L
  obtain ⟨i,j,Eq,ne⟩:=L
  obtain ⟨h,H⟩:=rank_three_pair_complement_singleton ne
  let t:=lowerTuple z h/lowerTuple z i
  let r:=fun v:Fin 3=>upperTuple z v/lowerTuple z i
  have D:RankThreeRepeatedLowerReduced Y 1 1 t r:=actual_rank_three_repeated_lower_reduced ny B z R Q ne Eq H
  obtain ⟨T,S,U⟩:=rank_three_level_one_reduced_symmetric_moment ny D
  obtain ⟨F1,F2⟩:=cubic_scaled_matter_products_nonzero ny one_ne_zero (r:=r)
    (fun i=>by simpa using D.firstRegular i)
  obtain ⟨G1,G2⟩:=cubic_scaled_matter_products_nonzero ny D.tNonzero D.secondRegular
  have One:=cubic_scaled_products_one Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
  rw [One.1] at F1
  rw [One.2] at F2
  rw [T] at G1 G2
  have nt:=D.tNonzero
  rw [T] at nt
  rw [rank_three_scaled_matter_product_actual Y r D.tNonzero,T] at U
  have M:=actual_rank_three_repeated_lower_full_normalized_remainder ny B z R Q ne Eq H
  change rankThreePureWeylUpperPolynomial Y 1 1 t (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
    %ₘrankThreeSymmetricCubic (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)=0 at M
  rw [T] at M
  exact ⟨_,_,_,nt,F1,F2,G1,G2,S,U,M⟩

def cubicInverseScaledMatterNumerator(Y:Flavors)(s1 s2 s3 t:ℂ):ℂ:=
  (Y 0*Y 1)^3*(cubicCartanProduct s1 s2 s3 (Y 2*t)*cubicCartanProduct s1 s2 s3 (Y 3*t))
def cubicInverseScaledMatterDenominator(Y:Flavors)(s1 s2 s3 t:ℂ):ℂ:=
  cubicScaledLetterProduct s1 s2 s3 (Y 0) t*cubicScaledLetterProduct s1 s2 s3 (Y 1) t
def cubicInverseScaledMatterProduct(Y:Flavors)(s1 s2 s3 t:ℂ):ℂ:=
  cubicInverseScaledMatterNumerator Y s1 s2 s3 t/cubicInverseScaledMatterDenominator Y s1 s2 s3 t

theorem cubic_scaled_letter_product_negative(r:Fin 3→ℂ)(c t:ℂ):
    (∏j:Fin 3,(c*r j-t))=-cubicScaledLetterProduct (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r) c t:=by
  rw [Fin.prod_univ_three]
  unfold cubicScaledLetterProduct ratioSymmOne ratioSymmTwo ratioSymmThree
  ring

theorem cubic_inverse_scaled_num_product(Y:Flavors)(r:Fin 3→ℂ)(t:ℂ):
    (Y 0*Y 1)^3*(∏j:Fin 3,edgeNum Y (r j) t)=
      cubicInverseScaledMatterNumerator Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r) t:=by
  unfold cubicInverseScaledMatterNumerator edgeNum
  rw [prod_mul_distrib,cubic_cartan_product_negative_actual r (Y 2*t),cubic_cartan_product_negative_actual r (Y 3*t)]
  ring

theorem cubic_inverse_scaled_den_product(Y:Flavors)(r:Fin 3→ℂ)(t:ℂ):
    (∏j:Fin 3,edgeDen Y (r j) t)=
      cubicInverseScaledMatterDenominator Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r) t:=by
  unfold cubicInverseScaledMatterDenominator edgeDen
  rw [prod_mul_distrib,cubic_scaled_letter_product_negative r (Y 0) t,cubic_scaled_letter_product_negative r (Y 1) t]
  ring

theorem rank_three_inverse_scaled_matter_product_actual(Y:Flavors)(r:Fin 3→ℂ)
    (nr:∀i,r i≠0)(t:ℂ):
    (∏j:Fin 3,matter Y (t/r j))=
      cubicInverseScaledMatterProduct Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r) t:=by
  simp_rw [←homogeneousLink_is_actual Y (nr _)]
  rw [homogeneous_factor_product Y r (fun _=>t) univ,card_univ,Fintype.card_fin]
  unfold cubicInverseScaledMatterProduct
  rw [cubic_inverse_scaled_num_product,cubic_inverse_scaled_den_product]

theorem cubic_inverse_scaled_matter_products_nonzero {Y:Flavors}(ny:∀a,Y a≠0){r:Fin 3→ℂ}{t:ℂ}
    (nr:∀i,r i≠0)(R:∀j,regular Y (t/r j)):
    cubicInverseScaledMatterNumerator Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r) t≠0∧
      cubicInverseScaledMatterDenominator Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r) t≠0:=by
  constructor
  · rw [←cubic_inverse_scaled_num_product]
    exact mul_ne_zero (pow_ne_zero 3 (mul_ne_zero (ny 0) (ny 1))) (prod_ne_zero_iff.mpr
      (fun j _=>(regular_homogeneous_edge (nr j) (R j)).1))
  · rw [←cubic_inverse_scaled_den_product]
    exact prod_ne_zero_iff.mpr (fun j _=>(regular_homogeneous_edge (nr j) (R j)).2)

theorem cubic_inverse_scaled_products_one(Y:Flavors)(s1 s2 s3:ℂ):
    cubicInverseScaledMatterNumerator Y s1 s2 s3 1=cubicInverseMatterNumerator Y s1 s2 s3∧
      cubicInverseScaledMatterDenominator Y s1 s2 s3 1=cubicInverseMatterDenominator Y s1 s2 s3:=by
  unfold cubicInverseScaledMatterNumerator cubicInverseScaledMatterDenominator cubicInverseMatterNumerator
    cubicInverseMatterDenominator cubicScaledLetterProduct cubicLetterProduct
  simp

structure RankThreeLevelOneUpperPureWeylCandidate(Y:Flavors)(s1 s2 s3:ℂ):Prop where
  nonzeroThird:s3≠0
  firstNumeratorNonzero:cubicInverseMatterNumerator Y s1 s2 s3≠0
  firstDenominatorNonzero:cubicInverseMatterDenominator Y s1 s2 s3≠0
  secondNumeratorNonzero:cubicInverseScaledMatterNumerator Y s1 s2 s3 s3≠0
  secondDenominatorNonzero:cubicInverseScaledMatterDenominator Y s1 s2 s3 s3≠0
  derivative:cubicInverseSlopeSum Y s1 s2 s3=1
  singletonRow:s3*cubicInverseScaledMatterProduct Y s1 s2 s3 s3=cubicInverseMatterProduct Y s1 s2 s3
  remainder:rankThreePureWeylLowerPolynomial Y 1 1 s3 s1 s2 s3%ₘrankThreeSymmetricCubic s1 s2 s3=0

theorem rank_three_level_one_full_upper_candidate
    {Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)(z:CoeffPoint 3)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows 1 1 Y (coefficientMap z)=0)
    (L:¬Function.Injective (upperTuple z)):
    ∃s1 s2 s3:ℂ,RankThreeLevelOneUpperPureWeylCandidate Y s1 s2 s3:=by
  unfold Function.Injective at L
  push_neg at L
  obtain ⟨i,j,Eq,ne⟩:=L
  obtain ⟨h,H⟩:=rank_three_pair_complement_singleton ne
  let t:=upperTuple z h/upperTuple z i
  let r:=fun v:Fin 3=>lowerTuple z v/upperTuple z i
  have D:RankThreeRepeatedUpperReduced Y 1 1 t r:=actual_rank_three_repeated_upper_reduced ny B one_ne_zero z R Q ne Eq H
  obtain ⟨T,S,U⟩:=rank_three_level_one_upper_reduced_symmetric_moment ny D
  obtain ⟨F1,F2⟩:=cubic_inverse_scaled_matter_products_nonzero ny D.rNonzero (t:=1)
    (fun i=>by simpa [one_div] using D.firstRegular i)
  obtain ⟨G1,G2⟩:=cubic_inverse_scaled_matter_products_nonzero ny D.rNonzero D.secondRegular
  have One:=cubic_inverse_scaled_products_one Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
  rw [One.1] at F1
  rw [One.2] at F2
  rw [T] at G1 G2
  have nt:=D.tNonzero
  rw [T] at nt
  rw [rank_three_inverse_scaled_matter_product_actual Y r D.rNonzero,T] at U
  have M:=actual_rank_three_repeated_upper_full_normalized_remainder ny B one_ne_zero z R Q ne Eq H
  change rankThreePureWeylLowerPolynomial Y 1 1 t (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
    %ₘrankThreeSymmetricCubic (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)=0 at M
  rw [T] at M
  exact ⟨_,_,_,nt,F1,F2,G1,G2,S,U,M⟩

theorem rank_three_level_one_pureWeyl_two_systems_suffice
    {Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)
    (L:∀s1 s2 s3:ℂ,¬RankThreeLevelOneLowerPureWeylCandidate Y s1 s2 s3)
    (U:∀s1 s2 s3:ℂ,¬RankThreeLevelOneUpperPureWeylCandidate Y s1 s2 s3)
    (z:CoeffPoint 3)(R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows 1 1 Y (coefficientMap z)=0):
    Function.Injective (lowerTuple z)∧Function.Injective (upperTuple z):=by
  constructor
  · by_contra H
    obtain ⟨s1,s2,s3,E⟩:=rank_three_level_one_full_lower_candidate ny B z R Q H
    exact L s1 s2 s3 E
  · by_contra H
    obtain ⟨s1,s2,s3,E⟩:=rank_three_level_one_full_upper_candidate ny B z R Q H
    exact U s1 s2 s3 E

#print axioms rank_three_level_one_full_lower_candidate
#print axioms rank_three_level_one_full_upper_candidate
#print axioms rank_three_level_one_pureWeyl_two_systems_suffice
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
