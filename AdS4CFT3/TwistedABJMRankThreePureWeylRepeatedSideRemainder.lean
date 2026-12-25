import AdS4CFT3.TwistedABJMRankThreePureWeylFullAlgebraicCandidates
/-! # Complete normalized remainder of the repeated lower node

The previous symmetric system retained the lower derivative
at the repeated anchor and the remaining singleton equation.
At t=1 all three lower roots coincide, and the actual
characteristic multiplicity demands an additional quadratic
jet. Keep the full cleared lower polynomial in symmetric
upper coordinates, scaled by the genuine original low row.
Its cubic divisor is exactly (X−1)^2(X−t), even when t=1.
The actual quotient divisibility then supplies its entire
monic remainder zero. This is the sharper exact pure-Weyl
algebraic test rather than assuming the t≠1 branch. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial

def rootScaledSymmetricCubic(s1 s2 s3 c:ℂ):ℂ[X]:=
  X^3-C (c*s1)*X^2+C (c^2*s2)*X-C (c^3*s3)
def variableScaledSymmetricCubic(s1 s2 s3 c:ℂ):ℂ[X]:=
  C (c^3)*X^3-C (c^2*s1)*X^2+C (c*s2)*X-C s3

theorem eval_root_scaled_symmetric_cubic(r:Fin 3→ℂ)(c w:ℂ):
    (rootScaledSymmetricCubic (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r) c).eval w=
      ∏i:Fin 3,(w-c*r i):=by
  rw [Fin.prod_univ_three]
  unfold rootScaledSymmetricCubic ratioSymmOne ratioSymmTwo ratioSymmThree
  simp only [eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C]
  ring

theorem eval_variable_scaled_symmetric_cubic(r:Fin 3→ℂ)(c w:ℂ):
    (variableScaledSymmetricCubic (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r) c).eval w=
      ∏i:Fin 3,(c*w-r i):=by
  rw [Fin.prod_univ_three]
  unfold variableScaledSymmetricCubic ratioSymmOne ratioSymmTwo ratioSymmThree
  simp only [eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C]
  ring

def rankThreeRepeatedLowerSidePolynomial(Y:Flavors)(k:ℕ)(s1 s2 s3:ℂ):ℂ[X]:=
  C (cubicMatterDenominator Y s1 s2 s3*(Y 0*Y 1)^3)*X^k*
    rootScaledSymmetricCubic s1 s2 s3 (Y 2)*rootScaledSymmetricCubic s1 s2 s3 (Y 3)-
      C (cubicMatterNumerator Y s1 s2 s3)*
        variableScaledSymmetricCubic s1 s2 s3 (Y 0)*variableScaledSymmetricCubic s1 s2 s3 (Y 1)

def repeatedRatioCubic(t:ℂ):ℂ[X]:=(X-1)^2*(X-C t)

theorem repeatedRatioCubic_monic(t:ℂ):(repeatedRatioCubic t).Monic:=by
  unfold repeatedRatioCubic
  exact (monic_X_sub_C (1:ℂ) |>.pow 2).mul (monic_X_sub_C t)

theorem repeated_normalized_characteristic
    (w:Fin 3→ℂ){i j h:Fin 3}(ne:i≠j)(E:(univ\{i,j}:Finset (Fin 3))={h})
    {t:ℂ}(I:w i=1)(J:w j=1)(H:w h=t):
    characteristic w=repeatedRatioCubic t:=by
  apply Polynomial.funext
  intro a
  rw [characteristic_eval,rank_three_product_split _ ne E,I,J,H]
  simp [repeatedRatioCubic,pow_two,mul_assoc]

theorem rank_three_scaled_repeated_lower_side_polynomial
    {Y:Flavors}{k:ℕ}{a:ℂ}{r y:Fin 3→ℂ}(V:∀v,y v=a*r v)
    (D:a^k*cubicMatterNumerator Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)=
      cubicMatterDenominator Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)):
    C (cubicMatterNumerator Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r))*
      (lowerRowPolynomial k Y y).comp (C a*X)=
        C (a^6)*rankThreeRepeatedLowerSidePolynomial Y k (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r):=by
  apply Polynomial.funext
  intro w
  rw [eval_mul,eval_C,eval_comp,eval_mul,eval_C,eval_X,actual_lower_polynomial_eval,eval_mul,eval_C]
  simp_rw [V,edgeNum_scale_exact,edgeDen_scale_exact]
  simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_pow]
  unfold rankThreeRepeatedLowerSidePolynomial
  simp only [eval_mul,eval_sub,eval_C,eval_X,eval_pow]
  rw [eval_root_scaled_symmetric_cubic,eval_root_scaled_symmetric_cubic,
    eval_variable_scaled_symmetric_cubic,eval_variable_scaled_symmetric_cubic]
  unfold edgeNum edgeDen
  rw [prod_mul_distrib,prod_mul_distrib]
  linear_combination (a^6*w^k*(Y 0*Y 1)^3*(∏i:Fin 3,(w-Y 2*r i))*(∏i:Fin 3,(w-Y 3*r i)))*D

theorem actual_rank_three_repeated_lower_side_remainder_zero
    {Y:Flavors}(ny:∀a,Y a≠0)(Bal:balanced Y){k:ℕ}{τ:ℂ}
    (z:CoeffPoint 3)(R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows k τ Y (coefficientMap z)=0)
    {i j h:Fin 3}(ne:i≠j)(eq:lowerTuple z i=lowerTuple z j)
    (E:(univ\{i,j}:Finset (Fin 3))={h}):
    let r:=fun j=>upperTuple z j/lowerTuple z i
    let t:=lowerTuple z h/lowerTuple z i
    rankThreeRepeatedLowerSidePolynomial Y k (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)%ₘ
      repeatedRatioCubic t=0:=by
  dsimp only
  let x:=lowerTuple z
  let y:=upperTuple z
  let a:=x i
  let t:=x h/a
  let r:=fun v:Fin 3=>y v/a
  let w:=fun v:Fin 3=>x v/a
  let M:=cubicMatterNumerator Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
  let D:=cubicMatterDenominator Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
  let P:=rankThreeRepeatedLowerSidePolynomial Y k (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
  have na:a≠0:=R.1 i
  have Wv(v:Fin 3):x v=a*w v:=by unfold w;field_simp [na]
  have Yv(v:Fin 3):y v=a*r v:=by unfold r;field_simp [na]
  have Wi:w i=1:=div_self na
  have Wj:w j=1:=by change x j/a=1;rw [show x j=a from eq.symm];exact div_self na
  have Wh:w h=t:=rfl
  have CW:=repeated_normalized_characteristic w ne E Wi Wj Wh
  change P%ₘrepeatedRatioCubic t=0
  rw [←CW]
  apply (modByMonic_eq_zero_iff_dvd (characteristic_monic w)).mpr
  have S:=zero_quotient_recovers_original ny Bal z R Q
  have L:a^k*rankThreeRatioMatterProduct Y r=1:=S.1 i
  rw [rank_three_ratio_matter_product_symmetric] at L
  change a^k*(M/D)=1 at L
  have nD:D≠0:=cubic_matter_denominator_nonzero (fun v=>R.2.2 i v)
  have DM:a^k*M=D:=by
    rw [←mul_div_assoc] at L
    simpa only [one_mul] using (div_eq_iff nD).mp L
  have Row:C M*(lowerRowPolynomial k Y y).comp (C a*Polynomial.X)=C (a^6)*P:=
    rank_three_scaled_repeated_lower_side_polynomial Yv DM
  obtain ⟨q,Hq⟩:=(quotient_zero_full_original_divisibility ny Bal z Q).1
  have Div:characteristic w∣(lowerRowPolynomial k Y y).comp (C a*Polynomial.X):=by
    refine ⟨C (a^3)*q.comp (C a*Polynomial.X),?_⟩
    rw [Hq,mul_comp,rank_three_scaled_characteristic_comp w x Wv]
    ring
  have H2:characteristic w∣C (a^6)*P:=by
    rw [←Row]
    exact dvd_mul_of_dvd_right Div _
  have I:IsUnit (C (a^6):ℂ[X]):=isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero 6 na))
  exact I.dvd_mul_left.mp H2

#print axioms actual_rank_three_repeated_lower_side_remainder_zero
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
