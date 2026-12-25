import AdS4CFT3.TwistedABJMRankThreePureWeylUpperRatioReduction
import AdS4CFT3.TwistedABJMRankThreePureWeylSymmetricMoments
import AdS4CFT3.TwistedABJMSimpleChiralRepeatedRowsGeneral
/-! # Symmetric cubic moments of the inverse-argument upper-repeat branch

Retain the upper-repeat actual matter ratios 1/r_i and their
negative logarithmic derivative sign. Using the homogeneous
link factors gives an inverse matter product whose numerator
is the pair of genuine cubic Cartan products with Y₂,Y₃ and
whose denominator is the pair of cubic letter products with
Y₀,Y₁. Inverting a single normalized letter reverses its
shifted logarithmic slope, so the negative actual derivative
sum is explicitly symmetric with inverse letters exchanged.
This gives the exact complementary algebraic chart without
assuming the inverse chemistry lies in the positive chamber. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

def cubicInverseMatterNumerator(Y:Flavors)(s1 s2 s3:ℂ):ℂ:=
  (Y 0*Y 1)^3*(cubicCartanProduct s1 s2 s3 (Y 2)*cubicCartanProduct s1 s2 s3 (Y 3))
def cubicInverseMatterDenominator(Y:Flavors)(s1 s2 s3:ℂ):ℂ:=
  cubicLetterProduct s1 s2 s3 (Y 0)*cubicLetterProduct s1 s2 s3 (Y 1)
def cubicInverseMatterProduct(Y:Flavors)(s1 s2 s3:ℂ):ℂ:=
  cubicInverseMatterNumerator Y s1 s2 s3/cubicInverseMatterDenominator Y s1 s2 s3

theorem cubic_cartan_product_negative_actual(r:Fin 3→ℂ)(c:ℂ):
    (∏j:Fin 3,(r j-c))=-cubicCartanProduct (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r) c:=by
  rw [Fin.prod_univ_three]
  unfold cubicCartanProduct ratioSymmOne ratioSymmTwo ratioSymmThree
  ring

theorem cubic_letter_product_negative_actual(r:Fin 3→ℂ)(c:ℂ):
    (∏j:Fin 3,(c*r j-1))=-cubicLetterProduct (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r) c:=by
  rw [Fin.prod_univ_three]
  unfold cubicLetterProduct ratioSymmOne ratioSymmTwo ratioSymmThree
  ring

theorem rank_three_inverse_ratio_matter_product_symmetric(Y:Flavors)(r:Fin 3→ℂ)(nr:∀i,r i≠0):
    rankThreeInverseMatterProduct Y r=
      cubicInverseMatterProduct Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r):=by
  have E(i:Fin 3):matter Y ((r i)⁻¹)=homogeneousLink Y (r i) 1:=by
    rw [homogeneousLink_is_actual _ (nr i),one_div]
  unfold rankThreeInverseMatterProduct cubicInverseMatterProduct cubicInverseMatterNumerator cubicInverseMatterDenominator
  simp_rw [E]
  rw [homogeneous_factor_product Y r (fun _=>1) univ,card_univ,Fintype.card_fin]
  simp only [edgeNum,edgeDen,mul_one,prod_mul_distrib]
  rw [cubic_cartan_product_negative_actual r (Y 2),cubic_cartan_product_negative_actual r (Y 3),
    cubic_letter_product_negative_actual r (Y 0),cubic_letter_product_negative_actual r (Y 1)]
  ring

theorem reciprocal_chiralSlope_shift {a:ℂ}(na:a≠0)(ns:a≠1):
    chiralSlope a⁻¹= -1-chiralSlope a:=by
  have K:1-a⁻¹≠0:=by
    intro E;apply ns
    have H:=sub_eq_zero.mp E
    have A:=congrArg Inv.inv H
    simpa using A.symm
  unfold chiralSlope
  field_simp [na,ns,sub_ne_zero.mpr ns.symm,K] <;>ring

def cubicInverseSlopeSum(Y:Flavors)(s1 s2 s3:ℂ):ℂ:=
  let f:=fun c=>cubicLetterSlopeNumerator s1 s2 s3 c/cubicLetterProduct s1 s2 s3 c
  f (Y 0)+f (Y 1)-f ((Y 2)⁻¹)-f ((Y 3)⁻¹)

theorem inverse_ratio_tangent_swap_letters {Y:Flavors}(ny:∀a,Y a≠0){r:ℂ}(nr:r≠0)
    (R:regular Y r⁻¹):
    -tangentEdge Y r⁻¹=
      chiralSlope (Y 0*r)+chiralSlope (Y 1*r)-chiralSlope ((Y 2)⁻¹*r)-chiralSlope ((Y 3)⁻¹*r):=by
  have E(a:Fin 4):normalizedLetter Y r⁻¹ a≠1:=by
    have H:powered 1 Y=Y:=funext (fun a=>pow_one (Y a))
    have T:regular (powered 1 Y) (r⁻¹^1):=by rw [H,pow_one];exact R
    simpa only [pow_one] using protected_letters_safe (d:=1) Y r⁻¹ T ny a
  have Z0:(Y 0*r)⁻¹=normalizedLetter Y r⁻¹ 0:=by
    change (Y 0*r)⁻¹=r⁻¹/Y 0
    rw [mul_inv_rev,div_eq_mul_inv]
  have Z1:(Y 1*r)⁻¹=normalizedLetter Y r⁻¹ 1:=by
    change (Y 1*r)⁻¹=r⁻¹/Y 1
    rw [mul_inv_rev,div_eq_mul_inv]
  have Z2:((Y 2)⁻¹*r)⁻¹=normalizedLetter Y r⁻¹ 2:=by
    change ((Y 2)⁻¹*r)⁻¹=Y 2*r⁻¹
    rw [mul_inv_rev,inv_inv,mul_comm]
  have Z3:((Y 3)⁻¹*r)⁻¹=normalizedLetter Y r⁻¹ 3:=by
    change ((Y 3)⁻¹*r)⁻¹=Y 3*r⁻¹
    rw [mul_inv_rev,inv_inv,mul_comm]
  have X0:Y 0*r≠1:=by intro H;have T:=E 0;rw [←Z0,H,inv_one] at T;exact T rfl
  have X1:Y 1*r≠1:=by intro H;have T:=E 1;rw [←Z1,H,inv_one] at T;exact T rfl
  have X2:(Y 2)⁻¹*r≠1:=by intro H;have T:=E 2;rw [←Z2,H,inv_one] at T;exact T rfl
  have X3:(Y 3)⁻¹*r≠1:=by intro H;have T:=E 3;rw [←Z3,H,inv_one] at T;exact T rfl
  rw [actual_slope_orientations Y _ R ny]
  unfold fourSlope orientationDifference
  dsimp only
  rw [←Z0,←Z1,←Z2,←Z3,reciprocal_chiralSlope_shift (mul_ne_zero (ny 0) nr) X0,
    reciprocal_chiralSlope_shift (mul_ne_zero (ny 1) nr) X1,
    reciprocal_chiralSlope_shift (mul_ne_zero (inv_ne_zero (ny 2)) nr) X2,
    reciprocal_chiralSlope_shift (mul_ne_zero (inv_ne_zero (ny 3)) nr) X3]
  ring

theorem rank_three_inverse_derivative_symmetric {Y:Flavors}(ny:∀a,Y a≠0)
    (r:Fin 3→ℂ)(nr:∀i,r i≠0)(R:∀i,regular Y (r i)⁻¹):
    -(∑i:Fin 3,tangentEdge Y (r i)⁻¹)=
      cubicInverseSlopeSum Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r):=by
  have E(a:Fin 4)(i:Fin 3):normalizedLetter Y (r i)⁻¹ a≠1:=by
    have H:powered 1 Y=Y:=funext (fun a=>pow_one (Y a))
    have T:regular (powered 1 Y) ((r i)⁻¹^1):=by rw [H,pow_one];exact R i
    simpa only [pow_one] using protected_letters_safe (d:=1) Y (r i)⁻¹ T ny a
  have G0(i:Fin 3):1-Y 0*r i≠0:=by
    intro H
    have T:=E 0 i
    change (r i)⁻¹/Y 0≠1 at T
    rw [div_eq_mul_inv,←mul_inv_rev] at T
    have K:=sub_eq_zero.mp H
    rw [←K,inv_one] at T
    exact T rfl
  have G1(i:Fin 3):1-Y 1*r i≠0:=by
    intro H
    have T:=E 1 i
    change (r i)⁻¹/Y 1≠1 at T
    rw [div_eq_mul_inv,←mul_inv_rev] at T
    rw [←sub_eq_zero.mp H,inv_one] at T
    exact T rfl
  have G2(i:Fin 3):1-(Y 2)⁻¹*r i≠0:=by
    intro H
    have T:=E 2 i
    change Y 2*(r i)⁻¹≠1 at T
    have K:((Y 2)⁻¹*r i)⁻¹=Y 2*(r i)⁻¹:=by rw [mul_inv_rev,inv_inv,mul_comm]
    rw [←K,←sub_eq_zero.mp H,inv_one] at T
    exact T rfl
  have G3(i:Fin 3):1-(Y 3)⁻¹*r i≠0:=by
    intro H
    have T:=E 3 i
    change Y 3*(r i)⁻¹≠1 at T
    have K:((Y 3)⁻¹*r i)⁻¹=Y 3*(r i)⁻¹:=by rw [mul_inv_rev,inv_inv,mul_comm]
    rw [←K,←sub_eq_zero.mp H,inv_one] at T
    exact T rfl
  rw [←sum_neg_distrib]
  simp_rw [fun i=>inverse_ratio_tangent_swap_letters ny (nr i) (R i)]
  simp only [sum_sub_distrib,sum_add_distrib]
  unfold cubicInverseSlopeSum
  rw [cubic_letter_slope_actual r _ G0,cubic_letter_slope_actual r _ G1,
    cubic_letter_slope_actual r _ G2,cubic_letter_slope_actual r _ G3]

theorem rank_three_level_one_upper_reduced_symmetric_moment
    {Y:Flavors}(ny:∀a,Y a≠0){t:ℂ}{r:Fin 3→ℂ}
    (D:RankThreeRepeatedUpperReduced Y 1 1 t r):
    t=ratioSymmThree r∧
      cubicInverseSlopeSum Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)=1∧
      t*(∏i:Fin 3,matter Y (t/r i))=
        cubicInverseMatterProduct Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r):=by
  have C:=D.cartan
  simp [Fin.prod_univ_three,ratioSymmThree] at C
  have S:=D.derivative
  rw [rank_three_inverse_derivative_symmetric ny r D.rNonzero D.firstRegular,Nat.cast_one] at S
  have M:=D.upperSingleton
  rw [pow_one,rank_three_inverse_ratio_matter_product_symmetric Y r D.rNonzero] at M
  exact ⟨C,S.symm,M⟩

#print axioms rank_three_inverse_ratio_matter_product_symmetric
#print axioms rank_three_inverse_derivative_symmetric
#print axioms rank_three_level_one_upper_reduced_symmetric_moment
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
