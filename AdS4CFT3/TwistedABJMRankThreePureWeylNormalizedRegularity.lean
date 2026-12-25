import AdS4CFT3.TwistedABJMRankThreePureWeylBothRemaindersConverseCore
/-! # Nonzero saturated cubic coordinates reconstruct true regular matter links

The nonzero-products in the two rank-three polynomial candidate
systems are exactly the nonzero denominator and numerator
conditions of all nine matter links. In either orientation the
third symmetric coordinate gives both a nonzero normalized
singleton and three nonzero opposite roots. These statements
are independent of root multiplicity and avoid spurious
roots introduced by clearing the rational Bethe equations. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial

theorem ratio_symmetric_third_nonzero_roots {r:Fin 3→ℂ}
    (H:ratioSymmThree r≠0):∀i,r i≠0:=by
  intro i
  fin_cases i
  · exact left_ne_zero_of_mul (left_ne_zero_of_mul H)
  · exact right_ne_zero_of_mul (left_ne_zero_of_mul H)
  · exact right_ne_zero_of_mul H

def repeatedNormalizedTuple(t:ℂ):Fin 3→ℂ:=![1,1,t]

theorem repeated_normalized_tuple_nonzero {t:ℂ}(nt:t≠0):
    ∀i,repeatedNormalizedTuple t i≠0:=by
  intro i
  fin_cases i <;> simp [repeatedNormalizedTuple,nt]

theorem repeated_normalized_tuple_characteristic(t:ℂ):
    characteristic (repeatedNormalizedTuple t)=repeatedRatioCubic t:=by
  apply repeated_normalized_characteristic (i:=0) (j:=1) (h:=2)
  · decide
  · decide
  · rfl
  · rfl
  · rfl

theorem saturated_scaled_lower_links
    {Y:Flavors}{r:Fin 3→ℂ}{t:ℂ}(nt:t≠0)
    (M:cubicScaledMatterNumerator Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r) t≠0)
    (D:cubicScaledMatterDenominator Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r) t≠0):
    ∀j,regular Y (r j/t):=by
  rw [←cubic_scaled_num_product] at M
  rw [←cubic_scaled_den_product] at D
  intro j
  have N:=right_ne_zero_of_mul M
  exact regular_homogeneous_ratio nt ⟨(prod_ne_zero_iff.mp N) j (mem_univ j),
    (prod_ne_zero_iff.mp D) j (mem_univ j)⟩

theorem saturated_scaled_upper_links
    {Y:Flavors}{r:Fin 3→ℂ}{t:ℂ}(nr:∀i,r i≠0)
    (M:cubicInverseScaledMatterNumerator Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r) t≠0)
    (D:cubicInverseScaledMatterDenominator Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r) t≠0):
    ∀j,regular Y (t/r j):=by
  rw [←cubic_inverse_scaled_num_product] at M
  rw [←cubic_inverse_scaled_den_product] at D
  intro j
  have N:=right_ne_zero_of_mul M
  exact regular_homogeneous_ratio (nr j) ⟨(prod_ne_zero_iff.mp N) j (mem_univ j),
    (prod_ne_zero_iff.mp D) j (mem_univ j)⟩

theorem lower_both_remainders_normalized_regular
    {Y:Flavors}{r:Fin 3→ℂ}
    (H:RankThreeLevelOneLowerBothRemainders Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)):
    configurationRegular Y (repeatedNormalizedTuple (ratioSymmThree r)) r:=by
  have One:=cubic_scaled_products_one Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
  have M:=H.firstNumeratorNonzero
  have D:=H.firstDenominatorNonzero
  rw [←One.1] at M
  rw [←One.2] at D
  have A:=saturated_scaled_lower_links one_ne_zero M D
  have B:=saturated_scaled_lower_links H.nonzeroThird H.secondNumeratorNonzero H.secondDenominatorNonzero
  refine ⟨repeated_normalized_tuple_nonzero H.nonzeroThird,
    ratio_symmetric_third_nonzero_roots H.nonzeroThird,?_⟩
  intro i j
  fin_cases i
  · exact A j
  · exact A j
  · exact B j

theorem upper_both_remainders_normalized_regular
    {Y:Flavors}{r:Fin 3→ℂ}
    (H:RankThreeLevelOneUpperBothRemainders Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)):
    configurationRegular Y r (repeatedNormalizedTuple (ratioSymmThree r)):=by
  have nr:=ratio_symmetric_third_nonzero_roots H.nonzeroThird
  have One:=cubic_inverse_scaled_products_one Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
  have M:=H.firstNumeratorNonzero
  have D:=H.firstDenominatorNonzero
  rw [←One.1] at M
  rw [←One.2] at D
  have A:=saturated_scaled_upper_links nr M D
  have B:=saturated_scaled_upper_links nr H.secondNumeratorNonzero H.secondDenominatorNonzero
  refine ⟨nr,repeated_normalized_tuple_nonzero H.nonzeroThird,?_⟩
  intro i j
  fin_cases j
  · exact A i
  · exact A i
  · exact B i

theorem configuration_regular_common_nonzero_scale
    {N:ℕ}{Y:Flavors}{a:ℂ}(na:a≠0){x y:Fin N→ℂ}
    (H:configurationRegular Y x y):
    configurationRegular Y (fun i=>a*x i) (fun j=>a*y j):=by
  refine ⟨fun i=>mul_ne_zero na (H.1 i),fun j=>mul_ne_zero na (H.2.1 j),?_⟩
  intro i j
  rw [mul_div_mul_left _ _ na]
  exact H.2.2 i j

#print axioms lower_both_remainders_normalized_regular
#print axioms upper_both_remainders_normalized_regular
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
