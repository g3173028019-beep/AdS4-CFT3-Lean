import AdS4CFT3.TwistedABJMRankThreePureWeylRatioReduction
import AdS4CFT3.TwistedABJMCyclicActualTransverseEdges
/-! # Symmetric cubic expressions of the rank-three pure-Weyl moments

For the three normalized upper roots r_j, retain their
elementary symmetric coordinates s1,s2,s3. The actual
matter product and the repeated-root slope sum are explicit
rational functions of these coordinates. At k=τ=1, the true
Cartan relation identifies t=s3, eliminating the third
lower-root ratio. The formulas therefore supply an exact
three-coordinate algebraic necessary test for the lower
pure-Weyl branch without sampling a scalar saddle or
replacing its microscopic derivative by a continuum slope. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

def ratioSymmOne(r:Fin 3→ℂ):ℂ:=r 0+r 1+r 2
def ratioSymmTwo(r:Fin 3→ℂ):ℂ:=r 0*r 1+r 0*r 2+r 1*r 2
def ratioSymmThree(r:Fin 3→ℂ):ℂ:=r 0*r 1*r 2

def cubicLetterProduct(s1 s2 s3 c:ℂ):ℂ:=1-c*s1+c^2*s2-c^3*s3
def cubicLetterSlopeNumerator(s1 s2 s3 c:ℂ):ℂ:=c*s1-2*c^2*s2+3*c^3*s3
def cubicCartanProduct(s1 s2 s3 a:ℂ):ℂ:=a^3-a^2*s1+a*s2-s3

theorem cubic_letter_product_actual(r:Fin 3→ℂ)(c:ℂ):
    (∏j:Fin 3,(1-c*r j))=cubicLetterProduct (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r) c:=by
  rw [Fin.prod_univ_three]
  unfold cubicLetterProduct ratioSymmOne ratioSymmTwo ratioSymmThree
  ring

theorem cubic_cartan_product_actual(r:Fin 3→ℂ)(c:ℂ):
    (∏j:Fin 3,(c-r j))=cubicCartanProduct (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r) c:=by
  rw [Fin.prod_univ_three]
  unfold cubicCartanProduct ratioSymmOne ratioSymmTwo ratioSymmThree
  ring

theorem cubic_letter_slope_actual(r:Fin 3→ℂ)(c:ℂ)
    (H:∀j,1-c*r j≠0):
    (∑j:Fin 3,chiralSlope (c*r j))=
      cubicLetterSlopeNumerator (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r) c/
        cubicLetterProduct (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r) c:=by
  rw [←cubic_letter_product_actual,Fin.prod_univ_three,Fin.sum_univ_three]
  unfold chiralSlope cubicLetterSlopeNumerator ratioSymmOne ratioSymmTwo ratioSymmThree
  field_simp [H 0,H 1,H 2] <;>ring

def cubicMatterProduct(Y:Flavors)(s1 s2 s3:ℂ):ℂ:=
  (Y 0*Y 1)^3*
    (cubicLetterProduct s1 s2 s3 (Y 2)*cubicLetterProduct s1 s2 s3 (Y 3))/
    (cubicCartanProduct s1 s2 s3 (Y 0)*cubicCartanProduct s1 s2 s3 (Y 1))

theorem rank_three_ratio_matter_product_symmetric(Y:Flavors)(r:Fin 3→ℂ):
    rankThreeRatioMatterProduct Y r=
      cubicMatterProduct Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r):=by
  unfold rankThreeRatioMatterProduct cubicMatterProduct matter numerator denominator
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_div_distrib,prod_mul_distrib,prod_mul_distrib]
  simp_rw [cubic_letter_product_actual,cubic_cartan_product_actual]
  ring

def cubicSlopeSum(Y:Flavors)(s1 s2 s3:ℂ):ℂ:=
  let f:=fun c=>cubicLetterSlopeNumerator s1 s2 s3 c/cubicLetterProduct s1 s2 s3 c
  f ((Y 0)⁻¹)+f ((Y 1)⁻¹)-f (Y 2)-f (Y 3)

theorem rank_three_ratio_derivative_symmetric
    {Y:Flavors}(ny:∀a,Y a≠0)(r:Fin 3→ℂ)(R:∀j,regular Y (r j)):
    (∑j:Fin 3,tangentEdge Y (r j))=
      cubicSlopeSum Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r):=by
  have E(a:Fin 4)(j:Fin 3):normalizedLetter Y (r j) a≠1:=by
    have R':regular (powered 1 Y) ((r j)^1):=by
      have P:powered 1 Y=Y:=funext (fun a=>pow_one (Y a))
      rw [P,pow_one]
      exact R j
    simpa only [pow_one] using protected_letters_safe (d:=1) Y (r j) R' ny a
  have S0(j:Fin 3):1-(Y 0)⁻¹*r j≠0:=by
    apply sub_ne_zero.mpr
    have D:=E 0 j
    change r j/Y 0≠1 at D
    rw [div_eq_mul_inv,mul_comm] at D
    exact D.symm
  have S1(j:Fin 3):1-(Y 1)⁻¹*r j≠0:=by
    apply sub_ne_zero.mpr
    have D:=E 1 j
    change r j/Y 1≠1 at D
    rw [div_eq_mul_inv,mul_comm] at D
    exact D.symm
  have S2(j:Fin 3):1-Y 2*r j≠0:=sub_ne_zero.mpr (E 2 j).symm
  have S3(j:Fin 3):1-Y 3*r j≠0:=sub_ne_zero.mpr (E 3 j).symm
  simp_rw [fun j=>actual_slope_orientations Y (r j) (R j) ny]
  unfold fourSlope orientationDifference cubicSlopeSum
  simp only [sum_sub_distrib,sum_add_distrib]
  change (∑j:Fin 3,chiralSlope (r j/Y 0))+(∑j:Fin 3,chiralSlope (r j/Y 1))-
      (∑j:Fin 3,chiralSlope (Y 2*r j))-(∑j:Fin 3,chiralSlope (Y 3*r j))=_
  have D0(j:Fin 3):r j/Y 0=(Y 0)⁻¹*r j:=by rw [div_eq_mul_inv,mul_comm]
  have D1(j:Fin 3):r j/Y 1=(Y 1)⁻¹*r j:=by rw [div_eq_mul_inv,mul_comm]
  simp_rw [D0,D1]
  rw [cubic_letter_slope_actual r _ S0,cubic_letter_slope_actual r _ S1,
    cubic_letter_slope_actual r _ S2,cubic_letter_slope_actual r _ S3]

theorem rank_three_level_one_reduced_symmetric_moment
    {Y:Flavors}(ny:∀a,Y a≠0){t:ℂ}{r:Fin 3→ℂ}
    (D:RankThreeRepeatedLowerReduced Y 1 1 t r):
    t=ratioSymmThree r∧
      cubicSlopeSum Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)=1∧
      t*(∏j:Fin 3,matter Y (r j/t))=
        cubicMatterProduct Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r):=by
  have C:=D.cartan
  simp [Fin.prod_univ_three,ratioSymmThree] at C
  have S:=D.derivative
  rw [rank_three_ratio_derivative_symmetric ny r D.firstRegular,Nat.cast_one] at S
  have M:=D.lowerSingleton
  rw [pow_one,rank_three_ratio_matter_product_symmetric] at M
  exact ⟨C,S.symm,M⟩

#print axioms rank_three_ratio_matter_product_symmetric
#print axioms rank_three_ratio_derivative_symmetric
#print axioms rank_three_level_one_reduced_symmetric_moment
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
