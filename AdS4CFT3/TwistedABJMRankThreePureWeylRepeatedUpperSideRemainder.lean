import AdS4CFT3.TwistedABJMRankThreePureWeylRepeatedSideRemainder
/-! # Complete normalized repeated-upper remainder, including the triple jet

For an actual repeated upper anchor ζ and lower ratios r,
the homogeneous cleared upper row under X↦ζX scales by
ζ^6. Its repeated anchor row gives τζ^k M=D in terms of
the symmetric inverse-matter numerator and denominator.
Thus the exact normalized upper polynomial retains
(D times its Chern-Simons/matter polynomial, minus M times
the denominator polynomial). Its characteristic divisor is
(X−1)^2(X−t), with a triple root if t=1. The full monic
remainder is zero at the original actual quotient root,
retaining the second derivative requirement absent from
simple repeated-anchor tests. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial

theorem rank_three_negated_product(r:Fin 3→ℂ):
    (∏i:Fin 3,-r i)=-(∏i:Fin 3,r i):=by
  rw [Fin.prod_univ_three,Fin.prod_univ_three]
  ring

def rankThreeRepeatedUpperSidePolynomial(Y:Flavors)(k:ℕ)(s1 s2 s3:ℂ):ℂ[X]:=
  C (cubicInverseMatterDenominator Y s1 s2 s3*(Y 0*Y 1)^3)*X^k*
    variableScaledSymmetricCubic s1 s2 s3 (Y 2)*variableScaledSymmetricCubic s1 s2 s3 (Y 3)-
      C (cubicInverseMatterNumerator Y s1 s2 s3)*
        rootScaledSymmetricCubic s1 s2 s3 (Y 0)*rootScaledSymmetricCubic s1 s2 s3 (Y 1)

theorem rank_three_scaled_repeated_upper_side_polynomial
    {Y:Flavors}{k:ℕ}{τ a:ℂ}{r x:Fin 3→ℂ}(V:∀v,x v=a*r v)
    (D:τ*a^k*cubicInverseMatterNumerator Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)=
      cubicInverseMatterDenominator Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)):
    C (cubicInverseMatterNumerator Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r))*
      (upperRowPolynomial k τ Y x).comp (C a*X)=
        C (a^6)*rankThreeRepeatedUpperSidePolynomial Y k (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r):=by
  apply Polynomial.funext
  intro w
  rw [eval_mul,eval_C,eval_comp,eval_mul,eval_C,eval_X,actual_upper_polynomial_eval,eval_mul,eval_C]
  simp_rw [V,edgeNum_scale_exact,edgeDen_scale_exact]
  simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_pow]
  unfold rankThreeRepeatedUpperSidePolynomial
  simp only [eval_mul,eval_sub,eval_C,eval_X,eval_pow]
  rw [eval_root_scaled_symmetric_cubic,eval_root_scaled_symmetric_cubic,
    eval_variable_scaled_symmetric_cubic,eval_variable_scaled_symmetric_cubic]
  unfold edgeNum edgeDen
  rw [prod_mul_distrib,prod_mul_distrib]
  have N2:(∏i:Fin 3,(r i-Y 2*w))=-(∏i:Fin 3,(Y 2*w-r i)):=by
    rw [←rank_three_negated_product]
    exact prod_congr rfl (fun i _=>by ring)
  have N3:(∏i:Fin 3,(r i-Y 3*w))=-(∏i:Fin 3,(Y 3*w-r i)):=by
    rw [←rank_three_negated_product]
    exact prod_congr rfl (fun i _=>by ring)
  have D0:(∏i:Fin 3,(Y 0*r i-w))=-(∏i:Fin 3,(w-Y 0*r i)):=by
    rw [←rank_three_negated_product]
    exact prod_congr rfl (fun i _=>by ring)
  have D1:(∏i:Fin 3,(Y 1*r i-w))=-(∏i:Fin 3,(w-Y 1*r i)):=by
    rw [←rank_three_negated_product]
    exact prod_congr rfl (fun i _=>by ring)
  rw [N2,N3,D0,D1]
  linear_combination (a^6*w^k*(Y 0*Y 1)^3*(∏i:Fin 3,(Y 2*w-r i))*(∏i:Fin 3,(Y 3*w-r i)))*D

theorem actual_rank_three_repeated_upper_side_remainder_zero
    {Y:Flavors}(ny:∀a,Y a≠0)(Bal:balanced Y){k:ℕ}{τ:ℂ}
    (z:CoeffPoint 3)(R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows k τ Y (coefficientMap z)=0)
    {i j h:Fin 3}(ne:i≠j)(eq:upperTuple z i=upperTuple z j)
    (E:(univ\{i,j}:Finset (Fin 3))={h}):
    let r:=fun j=>lowerTuple z j/upperTuple z i
    let t:=upperTuple z h/upperTuple z i
    rankThreeRepeatedUpperSidePolynomial Y k (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)%ₘ
      repeatedRatioCubic t=0:=by
  dsimp only
  let x:=lowerTuple z
  let y:=upperTuple z
  let a:=y i
  let t:=y h/a
  let r:=fun v:Fin 3=>x v/a
  let w:=fun v:Fin 3=>y v/a
  let M:=cubicInverseMatterNumerator Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
  let D:=cubicInverseMatterDenominator Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
  let P:=rankThreeRepeatedUpperSidePolynomial Y k (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
  have na:a≠0:=R.2.1 i
  have nr:∀v,r v≠0:=fun v=>div_ne_zero (R.1 v) na
  have Wv(v:Fin 3):y v=a*w v:=by unfold w;field_simp [na]
  have Xv(v:Fin 3):x v=a*r v:=by unfold r;field_simp [na]
  have rat1(v:Fin 3):y i/x v=(r v)⁻¹:=by simp [r,a,inv_div]
  have Reg:∀v,regular Y (r v)⁻¹:=fun v=>by rw [←rat1];exact R.2.2 v i
  have Wi:w i=1:=div_self na
  have Wj:w j=1:=by change y j/a=1;rw [show y j=a from eq.symm];exact div_self na
  have Wh:w h=t:=rfl
  have CW:=repeated_normalized_characteristic w ne E Wi Wj Wh
  change P%ₘrepeatedRatioCubic t=0
  rw [←CW]
  apply (modByMonic_eq_zero_iff_dvd (characteristic_monic w)).mpr
  have S:=zero_quotient_recovers_original ny Bal z R Q
  have L:τ*a^k*rankThreeInverseMatterProduct Y r=1:=by
    have T:=S.2 i
    unfold highRow at T
    change τ*(a^k*(∏v:Fin 3,matter Y (y i/x v)))=1 at T
    simp_rw [rat1] at T
    simpa only [mul_assoc,rankThreeInverseMatterProduct] using T
  rw [rank_three_inverse_ratio_matter_product_symmetric Y r nr] at L
  change τ*a^k*(M/D)=1 at L
  have nD:D≠0:=cubic_inverse_matter_denominator_nonzero nr Reg
  have DM:τ*a^k*M=D:=by
    rw [←mul_div_assoc] at L
    simpa only [one_mul] using (div_eq_iff nD).mp L
  have Row:C M*(upperRowPolynomial k τ Y x).comp (C a*Polynomial.X)=C (a^6)*P:=
    rank_three_scaled_repeated_upper_side_polynomial Xv DM
  obtain ⟨q,Hq⟩:=(quotient_zero_full_original_divisibility ny Bal z Q).2
  have Div:characteristic w∣(upperRowPolynomial k τ Y x).comp (C a*Polynomial.X):=by
    refine ⟨C (a^3)*q.comp (C a*Polynomial.X),?_⟩
    rw [Hq,mul_comp,rank_three_scaled_characteristic_comp w y Wv]
    ring
  have H2:characteristic w∣C (a^6)*P:=by
    rw [←Row]
    exact dvd_mul_of_dvd_right Div _
  have I:IsUnit (C (a^6):ℂ[X]):=isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero 6 na))
  exact I.dvd_mul_left.mp H2

#print axioms actual_rank_three_repeated_upper_side_remainder_zero
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
