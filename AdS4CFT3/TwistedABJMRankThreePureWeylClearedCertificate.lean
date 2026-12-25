import AdS4CFT3.TwistedABJMRankThreePureWeylFullAlgebraicCandidates
import AdS4CFT3.TwistedABJMRankThreeLevelOneDenseGenericRegion
/-! # Explicit cleared residual pure-Weyl certificate and full-index bridge

The rank-three level-one pure-Weyl systems can be expressed
as three-variable polynomial necessary conditions: the
four-letter derivative rational sum is cleared by the true
nonzero cubic factors, the singleton row by its true
matter denominators, and the full characteristic remainder
is kept with its monic cubic. Both node branches retain all
first and second divisor nonzero conditions. If those two
explicit cleared systems are certified empty, all matter-
regular quotient zeros are Weyl-distinct. Coupling this with
the independently checked open dense level-one chiral
resultant safe region gives continuity of the complete
signed original g≥2 active index. Emptiness of the two
systems is the remaining independent algebraic task. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial

def cubicFourSlopeCleared(s1 s2 s3 a b c d:ℂ):ℂ:=
  let P:=fun x=>cubicLetterProduct s1 s2 s3 x
  let Q:=fun x=>cubicLetterSlopeNumerator s1 s2 s3 x
  Q a*P b*P c*P d+Q b*P a*P c*P d-Q c*P a*P b*P d-Q d*P a*P b*P c-P a*P b*P c*P d

theorem cubic_four_slope_clear_of_eq_one
    {s1 s2 s3 a b c d:ℂ}
    (A:cubicLetterProduct s1 s2 s3 a≠0)
    (B:cubicLetterProduct s1 s2 s3 b≠0)
    (C':cubicLetterProduct s1 s2 s3 c≠0)
    (D:cubicLetterProduct s1 s2 s3 d≠0)
    (E:let P:=fun x=>cubicLetterProduct s1 s2 s3 x
      let Q:=fun x=>cubicLetterSlopeNumerator s1 s2 s3 x
      Q a/P a+Q b/P b-Q c/P c-Q d/P d=1):
    cubicFourSlopeCleared s1 s2 s3 a b c d=0:=by
  dsimp only at E
  unfold cubicFourSlopeCleared
  field_simp [A,B,C',D] at E
  linear_combination E

theorem cubic_letter_inverse_cartan_relation(s1 s2 s3:ℂ){a:ℂ}(na:a≠0):
    cubicLetterProduct s1 s2 s3 a⁻¹=cubicCartanProduct s1 s2 s3 a/a^3:=by
  unfold cubicLetterProduct cubicCartanProduct
  field_simp [na] <;>ring

def lowerPureWeylDerivativePolynomial(Y:Flavors)(s1 s2 s3:ℂ):ℂ:=
  cubicFourSlopeCleared s1 s2 s3 (Y 0)⁻¹ (Y 1)⁻¹ (Y 2) (Y 3)
def upperPureWeylDerivativePolynomial(Y:Flavors)(s1 s2 s3:ℂ):ℂ:=
  cubicFourSlopeCleared s1 s2 s3 (Y 0) (Y 1) (Y 2)⁻¹ (Y 3)⁻¹

def lowerPureWeylSingletonPolynomial(Y:Flavors)(s1 s2 s3:ℂ):ℂ:=
  s3*cubicScaledMatterNumerator Y s1 s2 s3 s3*cubicMatterDenominator Y s1 s2 s3-
    cubicMatterNumerator Y s1 s2 s3*cubicScaledMatterDenominator Y s1 s2 s3 s3
def upperPureWeylSingletonPolynomial(Y:Flavors)(s1 s2 s3:ℂ):ℂ:=
  s3*cubicInverseScaledMatterNumerator Y s1 s2 s3 s3*cubicInverseMatterDenominator Y s1 s2 s3-
    cubicInverseMatterNumerator Y s1 s2 s3*cubicInverseScaledMatterDenominator Y s1 s2 s3 s3

structure RankThreeLevelOneLowerClearedCandidate(Y:Flavors)(s1 s2 s3:ℂ):Prop where
  nonzeroThird:s3≠0
  firstNumeratorNonzero:cubicMatterNumerator Y s1 s2 s3≠0
  firstDenominatorNonzero:cubicMatterDenominator Y s1 s2 s3≠0
  secondNumeratorNonzero:cubicScaledMatterNumerator Y s1 s2 s3 s3≠0
  secondDenominatorNonzero:cubicScaledMatterDenominator Y s1 s2 s3 s3≠0
  derivativePolynomial:lowerPureWeylDerivativePolynomial Y s1 s2 s3=0
  singletonPolynomial:lowerPureWeylSingletonPolynomial Y s1 s2 s3=0
  remainder:rankThreePureWeylUpperPolynomial Y 1 1 s3 s1 s2 s3%ₘrankThreeSymmetricCubic s1 s2 s3=0

structure RankThreeLevelOneUpperClearedCandidate(Y:Flavors)(s1 s2 s3:ℂ):Prop where
  nonzeroThird:s3≠0
  firstNumeratorNonzero:cubicInverseMatterNumerator Y s1 s2 s3≠0
  firstDenominatorNonzero:cubicInverseMatterDenominator Y s1 s2 s3≠0
  secondNumeratorNonzero:cubicInverseScaledMatterNumerator Y s1 s2 s3 s3≠0
  secondDenominatorNonzero:cubicInverseScaledMatterDenominator Y s1 s2 s3 s3≠0
  derivativePolynomial:upperPureWeylDerivativePolynomial Y s1 s2 s3=0
  singletonPolynomial:upperPureWeylSingletonPolynomial Y s1 s2 s3=0
  remainder:rankThreePureWeylLowerPolynomial Y 1 1 s3 s1 s2 s3%ₘrankThreeSymmetricCubic s1 s2 s3=0

theorem RankThreeLevelOneLowerPureWeylCandidate.to_cleared
    {Y:Flavors}(ny:∀a,Y a≠0){s1 s2 s3:ℂ}(E:RankThreeLevelOneLowerPureWeylCandidate Y s1 s2 s3):
    RankThreeLevelOneLowerClearedCandidate Y s1 s2 s3:=by
  have n:=E.firstNumeratorNonzero
  have d:=E.firstDenominatorNonzero
  unfold cubicMatterNumerator at n
  unfold cubicMatterDenominator at d
  have A:cubicLetterProduct s1 s2 s3 (Y 0)⁻¹≠0:=by
    rw [cubic_letter_inverse_cartan_relation s1 s2 s3 (ny 0)]
    exact div_ne_zero (left_ne_zero_of_mul d) (pow_ne_zero _ (ny 0))
  have B:cubicLetterProduct s1 s2 s3 (Y 1)⁻¹≠0:=by
    rw [cubic_letter_inverse_cartan_relation s1 s2 s3 (ny 1)]
    exact div_ne_zero (right_ne_zero_of_mul d) (pow_ne_zero _ (ny 1))
  have C:=left_ne_zero_of_mul (right_ne_zero_of_mul n)
  have D:=right_ne_zero_of_mul (right_ne_zero_of_mul n)
  refine ⟨E.nonzeroThird,E.firstNumeratorNonzero,E.firstDenominatorNonzero,E.secondNumeratorNonzero,
    E.secondDenominatorNonzero,?_,?_,E.remainder⟩
  · exact cubic_four_slope_clear_of_eq_one A B C D E.derivative
  · have H:=E.singletonRow
    change s3*(cubicScaledMatterNumerator Y s1 s2 s3 s3/cubicScaledMatterDenominator Y s1 s2 s3 s3)=
      cubicMatterNumerator Y s1 s2 s3/cubicMatterDenominator Y s1 s2 s3 at H
    rw [←mul_div_assoc] at H
    have T: s3*cubicScaledMatterNumerator Y s1 s2 s3 s3*cubicMatterDenominator Y s1 s2 s3=
        cubicMatterNumerator Y s1 s2 s3*cubicScaledMatterDenominator Y s1 s2 s3 s3:=
      (div_eq_div_iff E.secondDenominatorNonzero E.firstDenominatorNonzero).mp H
    exact sub_eq_zero.mpr T

theorem RankThreeLevelOneUpperPureWeylCandidate.to_cleared
    {Y:Flavors}(ny:∀a,Y a≠0){s1 s2 s3:ℂ}(E:RankThreeLevelOneUpperPureWeylCandidate Y s1 s2 s3):
    RankThreeLevelOneUpperClearedCandidate Y s1 s2 s3:=by
  have n:=E.firstNumeratorNonzero
  have d:=E.firstDenominatorNonzero
  unfold cubicInverseMatterNumerator at n
  unfold cubicInverseMatterDenominator at d
  have A:=left_ne_zero_of_mul d
  have B:=right_ne_zero_of_mul d
  have C:cubicLetterProduct s1 s2 s3 (Y 2)⁻¹≠0:=by
    rw [cubic_letter_inverse_cartan_relation s1 s2 s3 (ny 2)]
    exact div_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul n)) (pow_ne_zero _ (ny 2))
  have D:cubicLetterProduct s1 s2 s3 (Y 3)⁻¹≠0:=by
    rw [cubic_letter_inverse_cartan_relation s1 s2 s3 (ny 3)]
    exact div_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul n)) (pow_ne_zero _ (ny 3))
  refine ⟨E.nonzeroThird,E.firstNumeratorNonzero,E.firstDenominatorNonzero,E.secondNumeratorNonzero,
    E.secondDenominatorNonzero,?_,?_,E.remainder⟩
  · exact cubic_four_slope_clear_of_eq_one A B C D E.derivative
  · have H:=E.singletonRow
    change s3*(cubicInverseScaledMatterNumerator Y s1 s2 s3 s3/cubicInverseScaledMatterDenominator Y s1 s2 s3 s3)=
      cubicInverseMatterNumerator Y s1 s2 s3/cubicInverseMatterDenominator Y s1 s2 s3 at H
    rw [←mul_div_assoc] at H
    have T:s3*cubicInverseScaledMatterNumerator Y s1 s2 s3 s3*cubicInverseMatterDenominator Y s1 s2 s3=
        cubicInverseMatterNumerator Y s1 s2 s3*cubicInverseScaledMatterDenominator Y s1 s2 s3 s3:=
      (div_eq_div_iff E.secondDenominatorNonzero E.firstDenominatorNonzero).mp H
    exact sub_eq_zero.mpr T

theorem level_one_cleared_pureWeyl_emptiness_sufficient
    {Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)
    (L:∀s1 s2 s3:ℂ,¬RankThreeLevelOneLowerClearedCandidate Y s1 s2 s3)
    (U:∀s1 s2 s3:ℂ,¬RankThreeLevelOneUpperClearedCandidate Y s1 s2 s3):
    pureWeylBoundaryExcludedAtRank 3 1 1 Y:=by
  intro z R Q _
  exact rank_three_level_one_pureWeyl_two_systems_suffice ny B
    (fun s1 s2 s3 E=>L s1 s2 s3 (E.to_cleared ny))
    (fun s1 s2 s3 E=>U s1 s2 s3 (E.to_cleared ny)) z R Q

theorem level_one_actual_full_index_continuous_of_cleared_pureWeyl_emptiness
    (θ:PrincipalAnglePoint)(mem:θ∈levelOneResultantSafePrincipal)(I:integerIndependent θ.val)
    (L:∀s1 s2 s3:ℂ,¬RankThreeLevelOneLowerClearedCandidate (phaseFugacity θ.val) s1 s2 s3)
    (U:∀s1 s2 s3:ℂ,¬RankThreeLevelOneUpperClearedCandidate (phaseFugacity θ.val) s1 s2 s3)
    (g:ℕ)(hg:2≤g)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    ContinuousAt (fun p:PrincipalAnglePoint=>originalActiveAllGenusIndex g n Bn 3 1 1
      (phaseFugacity_nonzero p.val) (phaseFugacity_balanced p.property)
      (principalHalfFugacity p.val)) θ:=
  level_one_resultant_safe_full_signed_index_continuous θ mem I
    (level_one_cleared_pureWeyl_emptiness_sufficient (phaseFugacity_nonzero θ.val)
      (phaseFugacity_balanced θ.property) L U) g hg n Bn

#print axioms level_one_cleared_pureWeyl_emptiness_sufficient
#print axioms level_one_actual_full_index_continuous_of_cleared_pureWeyl_emptiness
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
