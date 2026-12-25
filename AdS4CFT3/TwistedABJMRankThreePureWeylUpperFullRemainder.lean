import AdS4CFT3.TwistedABJMRankThreePureWeylFullRemainder
import AdS4CFT3.TwistedABJMRankThreePureWeylUpperSymmetricMoments
/-! # Full normalized lower cubic remainder for repeated upper quotient roots

For a genuine repeated upper anchor ζ, the lower coordinates
are ζr_i, and the upper coordinates ζ,ζ,ζt. Compose the
original cleared lower polynomial with X↦ζX and clear the
actual common inverse-matter product using the original
upper row τ ζ^k M=1. The result is ζ^6 times the explicit
symmetric reduced lower polynomial, whose coefficients
retain the original τ factor. The full original lower
characteristic divides the original polynomial, so the
entire normalized cubic divides the reduced polynomial
even when the lower coordinates repeat. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial

def homogeneousNumLowerPolynomial(Y:Flavors)(a:ℂ):ℂ[X]:=
  (X-C (Y 2*a))*(X-C (Y 3*a))
def homogeneousDenLowerPolynomial(Y:Flavors)(a:ℂ):ℂ[X]:=
  (C (Y 0)*X-C a)*(C (Y 1)*X-C a)

def rankThreePureWeylLowerPolynomial(Y:Flavors)(k:ℕ)(τ t s1 s2 s3:ℂ):ℂ[X]:=
  C ((Y 0*Y 1)^3*cubicInverseMatterDenominator Y s1 s2 s3)*X^k*
      (homogeneousNumLowerPolynomial Y 1)^2*homogeneousNumLowerPolynomial Y t-
    C (τ*cubicInverseMatterNumerator Y s1 s2 s3)*
      (homogeneousDenLowerPolynomial Y 1)^2*homogeneousDenLowerPolynomial Y t

theorem rank_three_repeated_upper_scaled_lower_polynomial
    {Y:Flavors}{k:ℕ}{τ a t D M:ℂ}{y:Fin 3→ℂ}
    {i j h:Fin 3}(ne:i≠j)(E:(univ\{i,j}:Finset (Fin 3))={h})
    (Xi:y i=a)(J:y j=a)(H:y h=a*t)(P:τ*a^k*M=D):
    C (τ*M)*(lowerRowPolynomial k Y y).comp (C a*Polynomial.X)=
      C (a^6)*(C ((Y 0*Y 1)^3*D)*Polynomial.X^k*
        (homogeneousNumLowerPolynomial Y 1)^2*homogeneousNumLowerPolynomial Y t-
        C (τ*M)*(homogeneousDenLowerPolynomial Y 1)^2*homogeneousDenLowerPolynomial Y t):=by
  apply Polynomial.funext
  intro w
  rw [eval_mul,eval_C,eval_comp,eval_mul,eval_C,eval_X,actual_lower_polynomial_eval,
    rank_three_product_split _ ne E,rank_three_product_split _ ne E,Xi,J,H]
  have A:edgeNum Y (a*w) a=a^2*edgeNum Y w 1:=by simpa only [mul_one] using edgeNum_scale_exact Y a w 1
  have B:edgeDen Y (a*w) a=a^2*edgeDen Y w 1:=by simpa only [mul_one] using edgeDen_scale_exact Y a w 1
  rw [A,edgeNum_scale_exact,B,edgeDen_scale_exact,mul_pow]
  unfold homogeneousNumLowerPolynomial homogeneousDenLowerPolynomial
  simp only [eval_mul,eval_sub,eval_C,eval_pow,eval_X,Fintype.card_fin]
  change (τ*M)*(a^k*w^k*(Y 0*Y 1)^3*
      (a^2*edgeNum Y w 1*(a^2*edgeNum Y w 1)*(a^2*edgeNum Y w t))-
      (a^2*edgeDen Y w 1*(a^2*edgeDen Y w 1)*(a^2*edgeDen Y w t)))=
    a^6*((Y 0*Y 1)^3*D*w^k*(edgeNum Y w 1)^2*edgeNum Y w t-
      (τ*M)*(edgeDen Y w 1)^2*edgeDen Y w t)
  linear_combination (a^6*(Y 0*Y 1)^3*w^k*(edgeNum Y w 1)^2*edgeNum Y w t)*P

theorem cubic_inverse_matter_denominator_nonzero
    {Y:Flavors}{r:Fin 3→ℂ}(nr:∀i,r i≠0)(R:∀i,regular Y (r i)⁻¹):
    cubicInverseMatterDenominator Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)≠0:=by
  have E(i:Fin 3):regularEdge Y (r i) 1:=regular_homogeneous_edge (nr i) (by simpa [one_div] using R i)
  have N:∀i,edgeDen Y (r i) 1≠0:=fun i=>(E i).2
  unfold cubicInverseMatterDenominator
  rw [←cubic_letter_product_actual,←cubic_letter_product_actual]
  apply mul_ne_zero
  · exact prod_ne_zero_iff.mpr (fun i _ h=>left_ne_zero_of_mul (N i) (by
      change Y 0*r i-1=0;linear_combination -h))
  · exact prod_ne_zero_iff.mpr (fun i _ h=>right_ne_zero_of_mul (N i) (by
      change Y 1*r i-1=0;linear_combination -h))

theorem actual_rank_three_repeated_upper_full_normalized_remainder
    {Y:Flavors}(ny:∀a,Y a≠0)(Bal:balanced Y){k:ℕ}{τ:ℂ}(nt:τ≠0)
    (z:CoeffPoint 3)(R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows k τ Y (coefficientMap z)=0)
    {i j h:Fin 3}(ne:i≠j)(eq:upperTuple z i=upperTuple z j)
    (E:(univ\{i,j}:Finset (Fin 3))={h}):
    let r:=fun j=>lowerTuple z j/upperTuple z i
    let t:=upperTuple z h/upperTuple z i
    rankThreePureWeylLowerPolynomial Y k τ t (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
      %ₘ rankThreeSymmetricCubic (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)=0:=by
  dsimp only
  let x:=lowerTuple z
  let y:=upperTuple z
  let a:=y i
  let t:=y h/a
  let r:=fun j:Fin 3=>x j/a
  let M:=cubicInverseMatterNumerator Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
  let D:=cubicInverseMatterDenominator Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
  let P:=rankThreePureWeylLowerPolynomial Y k τ t (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
  have na:a≠0:=R.2.1 i
  have nr:∀v,r v≠0:=fun v=>div_ne_zero (R.1 v) na
  have X:y h=a*t:=by unfold t;field_simp [na]
  have Yv(v:Fin 3):x v=a*r v:=by unfold r;field_simp [na]
  have rat1(v:Fin 3):y i/x v=(r v)⁻¹:=by simp [r,a,inv_div]
  have Reg:∀v,regular Y (r v)⁻¹:=fun v=>by rw [←rat1];exact R.2.2 v i
  change P%ₘrankThreeSymmetricCubic (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)=0
  rw [←rank_three_characteristic_symmetric_cubic]
  apply (modByMonic_eq_zero_iff_dvd (characteristic_monic r)).mpr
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
  have Row:C (τ*M)*(lowerRowPolynomial k Y y).comp (C a*Polynomial.X)=C (a^6)*P:=by
    exact rank_three_repeated_upper_scaled_lower_polynomial ne E rfl eq.symm X DM
  obtain ⟨w,Hw⟩:=(quotient_zero_full_original_divisibility ny Bal z Q).1
  have Div:characteristic r∣(lowerRowPolynomial k Y y).comp (C a*Polynomial.X):=by
    refine ⟨C (a^3)*w.comp (C a*Polynomial.X),?_⟩
    rw [Hw,mul_comp,rank_three_scaled_characteristic_comp r x Yv]
    ring
  have H2:characteristic r∣C (a^6)*P:=by
    rw [←Row]
    exact dvd_mul_of_dvd_right Div _
  have I:IsUnit (C (a^6):ℂ[X]):=isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero 6 na))
  exact I.dvd_mul_left.mp H2

#print axioms actual_rank_three_repeated_upper_full_normalized_remainder
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
