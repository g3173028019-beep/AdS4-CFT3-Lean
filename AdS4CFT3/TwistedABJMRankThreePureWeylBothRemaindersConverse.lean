import AdS4CFT3.TwistedABJMRankThreePureWeylNormalizedRegularity
/-! # Full two-remainder systems are equivalent to actual pure-Weyl quotient zeros

At level and topological fugacity one, the nonzero first
normalized matter products fix the common complex amplitude
uniquely as their denominator divided by numerator. Realize
the opposite characteristic cubic over ℂ, scale both tuples
by this amplitude, and transfer both full remainder conditions
back to the original cleared Bethe polynomials. The physical
matter factors remain nonzero by the saturated conditions.
This proves the exact converse, including all possible
multiplicity profiles and simultaneous degeneracy of both
nodes. It constructs a matter-regular *quotient zero*,
not an active regular Bethe vacuum. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial

theorem actual_level_one_lower_both_remainders_realizes
    {Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y){s1 s2 s3:ℂ}
    (H:RankThreeLevelOneLowerBothRemainders Y s1 s2 s3):
    ∃z:CoeffPoint 3,configurationRegular Y (lowerTuple z) (upperTuple z)∧
      quotientRows 1 1 Y (coefficientMap z)=0∧¬Function.Injective (lowerTuple z):=by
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
    rw [Cr]
    exact H'.oppositeRemainder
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
  let z:CoeffPoint 3:=Sum.elim x y
  refine ⟨z,?_,?_,?_⟩
  · change configurationRegular Y x y
    exact configuration_regular_common_nonzero_scale na (lower_both_remainders_normalized_regular H')
  · exact actual_full_original_divisibility_implies_quotient_zero ny B z L U
  · intro inj
    have eq:lowerTuple z 0=lowerTuple z 1:=rfl
    exact (by decide:(0:Fin 3)≠1) (inj eq)

set_option maxHeartbeats 800000 in
theorem actual_level_one_upper_both_remainders_realizes
    {Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y){s1 s2 s3:ℂ}
    (H:RankThreeLevelOneUpperBothRemainders Y s1 s2 s3):
    ∃z:CoeffPoint 3,configurationRegular Y (lowerTuple z) (upperTuple z)∧
      quotientRows 1 1 Y (coefficientMap z)=0∧¬Function.Injective (upperTuple z):=by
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
    rw [Cr]
    exact H'.oppositeRemainder
  have L:characteristic x∣lowerRowPolynomial 1 Y y:=by
    apply scaled_full_divisibility_converse na nM _ _ (characteristic r) Po
    · exact rank_three_scaled_characteristic_comp r x (fun _=>rfl)
    · have X:y 0=a:=by simp [y,w,repeatedNormalizedTuple]
      have J:y 1=a:=by simp [y,w,repeatedNormalizedTuple]
      have T:y 2=a*t:=rfl
      have F:=
        rank_three_repeated_upper_scaled_lower_polynomial (Y:=Y) (by decide:(0:Fin 3)≠1)
          (by decide:(univ\{(0:Fin 3),1}:Finset (Fin 3))={2}) X J T A
      simp only [Po,rankThreePureWeylLowerPolynomial,one_mul]
      exact (by simpa only [one_mul] using F)
    · exact Do
  have U:characteristic y∣upperRowPolynomial 1 1 Y x:=by
    apply scaled_full_divisibility_converse na nM _ _ (repeatedRatioCubic t) Pr
    · rw [rank_three_scaled_characteristic_comp w y (fun _=>rfl),Cw]
    · exact rank_three_scaled_repeated_upper_side_polynomial (fun _=>rfl) A
    · exact Dr
  let z:CoeffPoint 3:=Sum.elim x y
  refine ⟨z,?_,?_,?_⟩
  · change configurationRegular Y x y
    exact configuration_regular_common_nonzero_scale na (upper_both_remainders_normalized_regular H')
  · exact actual_full_original_divisibility_implies_quotient_zero ny B z L U
  · intro inj
    have eq:upperTuple z 0=upperTuple z 1:=rfl
    exact (by decide:(0:Fin 3)≠1) (inj eq)

theorem level_one_actual_pureWeyl_quotient_equiv_symmetric_two_remainders
    {Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y):
    (∃z:CoeffPoint 3,configurationRegular Y (lowerTuple z) (upperTuple z)∧
      quotientRows 1 1 Y (coefficientMap z)=0∧
      (¬Function.Injective (lowerTuple z)∨¬Function.Injective (upperTuple z)))↔
    ((∃s1 s2 s3:ℂ,RankThreeLevelOneLowerBothRemainders Y s1 s2 s3)∨
      (∃s1 s2 s3:ℂ,RankThreeLevelOneUpperBothRemainders Y s1 s2 s3)):=by
  constructor
  · rintro ⟨z,R,Q,L|U⟩
    · exact Or.inl (actual_level_one_lower_both_remainders ny B z R Q L)
    · exact Or.inr (actual_level_one_upper_both_remainders ny B z R Q U)
  · rintro (⟨s1,s2,s3,H⟩|⟨s1,s2,s3,H⟩)
    · obtain ⟨z,R,Q,L⟩:=actual_level_one_lower_both_remainders_realizes ny B H
      exact ⟨z,R,Q,Or.inl L⟩
    · obtain ⟨z,R,Q,U⟩:=actual_level_one_upper_both_remainders_realizes ny B H
      exact ⟨z,R,Q,Or.inr U⟩

#print axioms actual_level_one_lower_both_remainders_realizes
#print axioms actual_level_one_upper_both_remainders_realizes
#print axioms level_one_actual_pureWeyl_quotient_equiv_symmetric_two_remainders
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
