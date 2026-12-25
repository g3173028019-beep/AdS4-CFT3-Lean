import AdS4CFT3.TwistedABJMRankThreePureWeylSymmetricPolynomial
import AdS4CFT3.TwistedABJMSimpleChiralRepeatedRowsGeneral
/-! # Exact level-one one-node pure-Weyl lower algebraic certificate

A true N=3,k=τ=1 matter-regular quotient root with a
repeated lower coordinate and distinct upper coordinates
gives a simultaneous solution of an explicit symmetric
three-variable system. In addition to the cubic upper
polynomial remainder and repeated-row derivative equation,
the third lower row is retained as a homogeneous symmetric
matter-product equality and every actual first/second
matter divisor product remains nonzero. Consequently a
verified algebraic emptiness certificate for this system is
a sufficient exclusion of this genuine one-node pure-Weyl
branch, not an assumption about the underlying root count. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial

def cubicScaledLetterProduct(s1 s2 s3 c t:ℂ):ℂ:=
  t^3-c*t^2*s1+c^2*t*s2-c^3*s3

def cubicScaledMatterNumerator(Y:Flavors)(s1 s2 s3 t:ℂ):ℂ:=
  (Y 0*Y 1)^3*(cubicScaledLetterProduct s1 s2 s3 (Y 2) t*cubicScaledLetterProduct s1 s2 s3 (Y 3) t)
def cubicScaledMatterDenominator(Y:Flavors)(s1 s2 s3 t:ℂ):ℂ:=
  cubicCartanProduct s1 s2 s3 (Y 0*t)*cubicCartanProduct s1 s2 s3 (Y 1*t)
def cubicScaledMatterProduct(Y:Flavors)(s1 s2 s3 t:ℂ):ℂ:=
  cubicScaledMatterNumerator Y s1 s2 s3 t/cubicScaledMatterDenominator Y s1 s2 s3 t

theorem cubic_scaled_letter_product_actual(r:Fin 3→ℂ)(c t:ℂ):
    (∏j:Fin 3,(t-c*r j))=cubicScaledLetterProduct (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r) c t:=by
  rw [Fin.prod_univ_three]
  unfold cubicScaledLetterProduct ratioSymmOne ratioSymmTwo ratioSymmThree
  ring

theorem cubic_scaled_num_product(Y:Flavors)(r:Fin 3→ℂ)(t:ℂ):
    (Y 0*Y 1)^3*(∏j:Fin 3,edgeNum Y t (r j))=
      cubicScaledMatterNumerator Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r) t:=by
  unfold cubicScaledMatterNumerator edgeNum
  rw [prod_mul_distrib,cubic_scaled_letter_product_actual,cubic_scaled_letter_product_actual]

theorem cubic_scaled_den_product(Y:Flavors)(r:Fin 3→ℂ)(t:ℂ):
    (∏j:Fin 3,edgeDen Y t (r j))=
      cubicScaledMatterDenominator Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r) t:=by
  unfold cubicScaledMatterDenominator edgeDen
  rw [prod_mul_distrib,cubic_cartan_product_actual,cubic_cartan_product_actual]

theorem rank_three_scaled_matter_product_actual(Y:Flavors)(r:Fin 3→ℂ)
    {t:ℂ}(nt:t≠0):
    (∏j:Fin 3,matter Y (r j/t))=
      cubicScaledMatterProduct Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r) t:=by
  simp_rw [←homogeneousLink_is_actual Y nt]
  rw [homogeneous_factor_product Y (fun _=>t) r univ,card_univ,Fintype.card_fin]
  unfold cubicScaledMatterProduct
  rw [cubic_scaled_num_product,cubic_scaled_den_product]

theorem cubic_scaled_matter_products_nonzero {Y:Flavors}(ny:∀a,Y a≠0){r:Fin 3→ℂ}{t:ℂ}
    (nt:t≠0)(R:∀j,regular Y (r j/t)):
    cubicScaledMatterNumerator Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r) t≠0∧
      cubicScaledMatterDenominator Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r) t≠0:=by
  constructor
  · rw [←cubic_scaled_num_product]
    exact mul_ne_zero (pow_ne_zero 3 (mul_ne_zero (ny 0) (ny 1))) (prod_ne_zero_iff.mpr
      (fun j _=>(regular_homogeneous_edge nt (R j)).1))
  · rw [←cubic_scaled_den_product]
    exact prod_ne_zero_iff.mpr (fun j _=>(regular_homogeneous_edge nt (R j)).2)

theorem cubic_scaled_products_one(Y:Flavors)(s1 s2 s3:ℂ):
    cubicScaledMatterNumerator Y s1 s2 s3 1=cubicMatterNumerator Y s1 s2 s3∧
      cubicScaledMatterDenominator Y s1 s2 s3 1=cubicMatterDenominator Y s1 s2 s3:=by
  unfold cubicScaledMatterNumerator cubicScaledMatterDenominator cubicMatterNumerator cubicMatterDenominator
    cubicScaledLetterProduct cubicLetterProduct
  simp

structure RankThreeLevelOneLowerPureWeylCandidate(Y:Flavors)(s1 s2 s3:ℂ):Prop where
  nonzeroThird:s3≠0
  firstNumeratorNonzero:cubicMatterNumerator Y s1 s2 s3≠0
  firstDenominatorNonzero:cubicMatterDenominator Y s1 s2 s3≠0
  secondNumeratorNonzero:cubicScaledMatterNumerator Y s1 s2 s3 s3≠0
  secondDenominatorNonzero:cubicScaledMatterDenominator Y s1 s2 s3 s3≠0
  derivative:cubicSlopeSum Y s1 s2 s3=1
  singletonRow:s3*cubicScaledMatterProduct Y s1 s2 s3 s3=cubicMatterProduct Y s1 s2 s3
  remainder:rankThreePureWeylUpperPolynomial Y 1 1 s3 s1 s2 s3%ₘrankThreeSymmetricCubic s1 s2 s3=0

theorem rank_three_level_one_reduced_lower_algebraic_candidate
    {Y:Flavors}(ny:∀a,Y a≠0){t:ℂ}{r:Fin 3→ℂ}
    (D:RankThreeRepeatedLowerReduced Y 1 1 t r)(I:Function.Injective r):
    RankThreeLevelOneLowerPureWeylCandidate Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r):=by
  obtain ⟨T,S,L⟩:=rank_three_level_one_reduced_symmetric_moment ny D
  obtain ⟨F1,F2⟩:=cubic_scaled_matter_products_nonzero ny one_ne_zero (r:=r)
    (fun i=>by simpa using D.firstRegular i)
  obtain ⟨G1,G2⟩:=cubic_scaled_matter_products_nonzero ny D.tNonzero D.secondRegular
  have One:=cubic_scaled_products_one Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
  rw [One.1] at F1
  rw [One.2] at F2
  rw [T] at G1 G2
  have nt:=D.tNonzero
  rw [T] at nt
  rw [rank_three_scaled_matter_product_actual Y r D.tNonzero,T] at L
  exact ⟨nt,F1,F2,G1,G2,S,L,rank_three_level_one_upper_cubic_remainder_zero D I⟩

theorem rank_three_level_one_actual_lower_only_pureWeyl_candidate
    {Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)(z:CoeffPoint 3)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows 1 1 Y (coefficientMap z)=0)
    (L:¬Function.Injective (lowerTuple z))(U:Function.Injective (upperTuple z)):
    ∃s1 s2 s3:ℂ,RankThreeLevelOneLowerPureWeylCandidate Y s1 s2 s3:=by
  unfold Function.Injective at L
  push_neg at L
  obtain ⟨i,j,E,ne⟩:=L
  obtain ⟨h,H⟩:=rank_three_pair_complement_singleton ne
  have D:=actual_rank_three_repeated_lower_reduced ny B z R Q ne E H
  let r:=fun v:Fin 3=>upperTuple z v/lowerTuple z i
  have I:Function.Injective r:=by
    intro a b T
    apply U
    exact (div_left_inj₀ (R.1 i)).mp T
  exact ⟨_,_,_,rank_three_level_one_reduced_lower_algebraic_candidate ny D I⟩

#print axioms rank_three_level_one_actual_lower_only_pureWeyl_candidate
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
