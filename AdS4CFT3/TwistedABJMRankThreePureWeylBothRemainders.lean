import AdS4CFT3.TwistedABJMRankThreePureWeylFullAlgebraicCandidates
import AdS4CFT3.TwistedABJMRankThreePureWeylRepeatedUpperSideRemainder
/-! # Exact full two-remainder necessary system for a true rank-three pure-Weyl root

Instead of keeping only the derivative and singleton row on
the repeated node, retain its full normalized cubic remainder
zero modulo (X−1)^2(X−s3). This includes the second derivative
at the triple root s3=1. The opposite normalized cubic
remainder also retains its full multiplicity. A true regular
N=3,k=τ=1 quotient root with any repeated gauge coordinate
therefore gives a solution of one of these two symmetric
two-remainder systems, with the entire genuine numerator and
denominator products nonzero. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Polynomial

structure RankThreeLevelOneLowerBothRemainders(Y:Flavors)(s1 s2 s3:ℂ):Prop where
  nonzeroThird:s3≠0
  firstNumeratorNonzero:cubicMatterNumerator Y s1 s2 s3≠0
  firstDenominatorNonzero:cubicMatterDenominator Y s1 s2 s3≠0
  secondNumeratorNonzero:cubicScaledMatterNumerator Y s1 s2 s3 s3≠0
  secondDenominatorNonzero:cubicScaledMatterDenominator Y s1 s2 s3 s3≠0
  oppositeRemainder:rankThreePureWeylUpperPolynomial Y 1 1 s3 s1 s2 s3%ₘrankThreeSymmetricCubic s1 s2 s3=0
  repeatedRemainder:rankThreeRepeatedLowerSidePolynomial Y 1 s1 s2 s3%ₘrepeatedRatioCubic s3=0

structure RankThreeLevelOneUpperBothRemainders(Y:Flavors)(s1 s2 s3:ℂ):Prop where
  nonzeroThird:s3≠0
  firstNumeratorNonzero:cubicInverseMatterNumerator Y s1 s2 s3≠0
  firstDenominatorNonzero:cubicInverseMatterDenominator Y s1 s2 s3≠0
  secondNumeratorNonzero:cubicInverseScaledMatterNumerator Y s1 s2 s3 s3≠0
  secondDenominatorNonzero:cubicInverseScaledMatterDenominator Y s1 s2 s3 s3≠0
  oppositeRemainder:rankThreePureWeylLowerPolynomial Y 1 1 s3 s1 s2 s3%ₘrankThreeSymmetricCubic s1 s2 s3=0
  repeatedRemainder:rankThreeRepeatedUpperSidePolynomial Y 1 s1 s2 s3%ₘrepeatedRatioCubic s3=0

theorem actual_level_one_lower_both_remainders {Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)
    (z:CoeffPoint 3)(R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows 1 1 Y (coefficientMap z)=0)
    (L:¬Function.Injective (lowerTuple z)):
    ∃s1 s2 s3:ℂ,RankThreeLevelOneLowerBothRemainders Y s1 s2 s3:=by
  unfold Function.Injective at L
  push_neg at L
  obtain ⟨i,j,Eq,ne⟩:=L
  obtain ⟨h,H⟩:=rank_three_pair_complement_singleton ne
  let t:=lowerTuple z h/lowerTuple z i
  let r:=fun v:Fin 3=>upperTuple z v/lowerTuple z i
  have D:RankThreeRepeatedLowerReduced Y 1 1 t r:=actual_rank_three_repeated_lower_reduced ny B z R Q ne Eq H
  have T:=D.cartan
  simp [Fin.prod_univ_three] at T
  change t=ratioSymmThree r at T
  obtain ⟨F1,F2⟩:=cubic_scaled_matter_products_nonzero ny one_ne_zero (r:=r)
    (fun i=>by simpa using D.firstRegular i)
  obtain ⟨G1,G2⟩:=cubic_scaled_matter_products_nonzero ny D.tNonzero D.secondRegular
  have One:=cubic_scaled_products_one Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
  rw [One.1] at F1
  rw [One.2] at F2
  rw [T] at G1 G2
  have nt:=D.tNonzero
  rw [T] at nt
  have U:=actual_rank_three_repeated_lower_full_normalized_remainder ny B z R Q ne Eq H
  change rankThreePureWeylUpperPolynomial Y 1 1 t (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
    %ₘrankThreeSymmetricCubic (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)=0 at U
  rw [T] at U
  have A:=actual_rank_three_repeated_lower_side_remainder_zero ny B z R Q ne Eq H
  change rankThreeRepeatedLowerSidePolynomial Y 1 (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
    %ₘrepeatedRatioCubic t=0 at A
  rw [T] at A
  exact ⟨_,_,_,nt,F1,F2,G1,G2,U,A⟩

theorem actual_level_one_upper_both_remainders {Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)
    (z:CoeffPoint 3)(R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows 1 1 Y (coefficientMap z)=0)
    (L:¬Function.Injective (upperTuple z)):
    ∃s1 s2 s3:ℂ,RankThreeLevelOneUpperBothRemainders Y s1 s2 s3:=by
  unfold Function.Injective at L
  push_neg at L
  obtain ⟨i,j,Eq,ne⟩:=L
  obtain ⟨h,H⟩:=rank_three_pair_complement_singleton ne
  let t:=upperTuple z h/upperTuple z i
  let r:=fun v:Fin 3=>lowerTuple z v/upperTuple z i
  have D:RankThreeRepeatedUpperReduced Y 1 1 t r:=actual_rank_three_repeated_upper_reduced ny B one_ne_zero z R Q ne Eq H
  have T:=D.cartan
  simp [Fin.prod_univ_three] at T
  change t=ratioSymmThree r at T
  obtain ⟨F1,F2⟩:=cubic_inverse_scaled_matter_products_nonzero ny D.rNonzero (t:=1)
    (fun i=>by simpa [one_div] using D.firstRegular i)
  obtain ⟨G1,G2⟩:=cubic_inverse_scaled_matter_products_nonzero ny D.rNonzero D.secondRegular
  have One:=cubic_inverse_scaled_products_one Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
  rw [One.1] at F1
  rw [One.2] at F2
  rw [T] at G1 G2
  have nt:=D.tNonzero
  rw [T] at nt
  have U:=actual_rank_three_repeated_upper_full_normalized_remainder ny B one_ne_zero z R Q ne Eq H
  change rankThreePureWeylLowerPolynomial Y 1 1 t (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
    %ₘrankThreeSymmetricCubic (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)=0 at U
  rw [T] at U
  have A:=actual_rank_three_repeated_upper_side_remainder_zero ny B z R Q ne Eq H
  change rankThreeRepeatedUpperSidePolynomial Y 1 (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
    %ₘrepeatedRatioCubic t=0 at A
  rw [T] at A
  exact ⟨_,_,_,nt,F1,F2,G1,G2,U,A⟩

theorem actual_level_one_pureWeyl_two_remainders_emptiness_sufficient
    {Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)
    (L:∀s1 s2 s3:ℂ,¬RankThreeLevelOneLowerBothRemainders Y s1 s2 s3)
    (U:∀s1 s2 s3:ℂ,¬RankThreeLevelOneUpperBothRemainders Y s1 s2 s3)
    (z:CoeffPoint 3)(R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows 1 1 Y (coefficientMap z)=0):
    Function.Injective (lowerTuple z)∧Function.Injective (upperTuple z):=by
  constructor
  · by_contra H
    obtain ⟨s1,s2,s3,C⟩:=actual_level_one_lower_both_remainders ny B z R Q H
    exact L s1 s2 s3 C
  · by_contra H
    obtain ⟨s1,s2,s3,C⟩:=actual_level_one_upper_both_remainders ny B z R Q H
    exact U s1 s2 s3 C

#print axioms actual_level_one_lower_both_remainders
#print axioms actual_level_one_upper_both_remainders
#print axioms actual_level_one_pureWeyl_two_remainders_emptiness_sufficient
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
