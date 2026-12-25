import AdS4CFT3.TwistedABJMRankThreePureWeylSymmetricMoments
/-! # Explicit upper polynomial in the symmetric pure-Weyl branch coordinates

A rank-three repeated lower ratio configuration satisfies one
upper polynomial at each of its three actual normalized
upper roots. Replace the full matter product by its explicit
symmetric cubic numerator/denominator; using homogeneous
matter factors at lower ratios 1,1,t retains the genuine
degree-k+6 polynomial with no t-inverse denominator. If
the upper roots are distinct, their monic cubic divides this
polynomial. At k=τ=1, t=s3 by Cartan, so its monic remainder
has three exact scalar coefficient equations in the three
symmetric coordinates, in addition to the true lower
derivative condition. This is an explicit necessary
algebraic certificate interface, not a solved resultant. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Complex Polynomial

def cubicMatterNumerator(Y:Flavors)(s1 s2 s3:ℂ):ℂ:=
  (Y 0*Y 1)^3*(cubicLetterProduct s1 s2 s3 (Y 2)*cubicLetterProduct s1 s2 s3 (Y 3))
def cubicMatterDenominator(Y:Flavors)(s1 s2 s3:ℂ):ℂ:=
  cubicCartanProduct s1 s2 s3 (Y 0)*cubicCartanProduct s1 s2 s3 (Y 1)

def homogeneousNumUpperPolynomial(Y:Flavors)(a:ℂ):ℂ[X]:=
  (C a-C (Y 2)*X)*(C a-C (Y 3)*X)
def homogeneousDenUpperPolynomial(Y:Flavors)(a:ℂ):ℂ[X]:=
  (C (Y 0*a)-X)*(C (Y 1*a)-X)

def rankThreePureWeylUpperPolynomial(Y:Flavors)(k:ℕ)(τ t s1 s2 s3:ℂ):ℂ[X]:=
  C (τ*(Y 0*Y 1)^3*cubicMatterDenominator Y s1 s2 s3)*X^k*
    (homogeneousNumUpperPolynomial Y 1)^2*homogeneousNumUpperPolynomial Y t-
      C (cubicMatterNumerator Y s1 s2 s3)*
        (homogeneousDenUpperPolynomial Y 1)^2*homogeneousDenUpperPolynomial Y t

def rankThreeSymmetricCubic(s1 s2 s3:ℂ):ℂ[X]:=X^3-C s1*X^2+C s2*X-C s3

theorem rank_three_characteristic_symmetric_cubic(r:Fin 3→ℂ):
    characteristic r=rankThreeSymmetricCubic (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r):=by
  unfold characteristic rankThreeSymmetricCubic ratioSymmOne ratioSymmTwo ratioSymmThree
  rw [Fin.prod_univ_three]
  simp only [map_add,map_mul,map_pow]
  ring

theorem cubic_matter_denominator_nonzero {Y:Flavors}{r:Fin 3→ℂ}
    (R:∀j,regular Y (r j)):
    cubicMatterDenominator Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)≠0:=by
  unfold cubicMatterDenominator
  rw [←cubic_cartan_product_actual,←cubic_cartan_product_actual]
  exact mul_ne_zero (prod_ne_zero_iff.mpr (fun j _=>left_ne_zero_of_mul (R j).2))
    (prod_ne_zero_iff.mpr (fun j _=>right_ne_zero_of_mul (R j).2))

theorem rank_three_reduced_upper_polynomial_root
    {Y:Flavors}{k:ℕ}{τ t:ℂ}{r:Fin 3→ℂ}(D:RankThreeRepeatedLowerReduced Y k τ t r)(j:Fin 3):
    (rankThreePureWeylUpperPolynomial Y k τ t (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)).eval (r j)=0:=by
  have R1:regularEdge Y 1 (r j):=regular_homogeneous_edge one_ne_zero (by simpa using D.firstRegular j)
  have Rt:regularEdge Y t (r j):=regular_homogeneous_edge D.tNonzero (D.secondRegular j)
  have M:=rank_three_ratio_matter_product_symmetric Y r
  have N:=cubic_matter_denominator_nonzero D.firstRegular
  have E:=D.upperRows j
  rw [M,←homogeneousLink_is_actual Y D.tNonzero] at E
  have T:homogeneousLink Y 1 (r j)=matter Y (r j):=by simpa using homogeneousLink_is_actual Y (show (1:ℂ)≠0 by norm_num) (y:=r j)
  rw [←T] at E
  unfold homogeneousLink cubicMatterProduct at E
  unfold rankThreePureWeylUpperPolynomial homogeneousNumUpperPolynomial homogeneousDenUpperPolynomial
  simp only [eval_sub,eval_mul,eval_C,eval_X,eval_pow,edgeNum,edgeDen]
  rw [sub_eq_zero]
  change τ*(Y 0*Y 1)^3*cubicMatterDenominator Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)*
      (r j)^k*(edgeNum Y 1 (r j))^2*edgeNum Y t (r j)=
    cubicMatterNumerator Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)*
      (edgeDen Y 1 (r j))^2*edgeDen Y t (r j)
  unfold cubicMatterNumerator cubicMatterDenominator at *
  field_simp [R1.2,Rt.2,N] at E
  have E':=(eq_div_iff N).mp E
  linear_combination E'

theorem rank_three_reduced_upper_remainder_zero
    {Y:Flavors}{k:ℕ}{τ t:ℂ}{r:Fin 3→ℂ}(D:RankThreeRepeatedLowerReduced Y k τ t r)
    (I:Function.Injective r):
    rankThreePureWeylUpperPolynomial Y k τ t (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
      %ₘ rankThreeSymmetricCubic (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)=0:=by
  rw [←rank_three_characteristic_symmetric_cubic]
  apply (modByMonic_eq_zero_iff_dvd (characteristic_monic r)).mpr
  exact injective_characteristic_divides I (rank_three_reduced_upper_polynomial_root D)

theorem rank_three_level_one_upper_cubic_remainder_zero
    {Y:Flavors}{t:ℂ}{r:Fin 3→ℂ}(D:RankThreeRepeatedLowerReduced Y 1 1 t r)
    (I:Function.Injective r):
    rankThreePureWeylUpperPolynomial Y 1 1 (ratioSymmThree r) (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
      %ₘ rankThreeSymmetricCubic (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)=0:=by
  have T:=D.cartan
  simp [Fin.prod_univ_three,ratioSymmThree] at T
  change t=ratioSymmThree r at T
  have E:=rank_three_reduced_upper_remainder_zero D I
  rw [T] at E
  exact E

#print axioms rank_three_reduced_upper_polynomial_root
#print axioms rank_three_level_one_upper_cubic_remainder_zero
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
