import AdS4CFT3.TwistedABJMRankThreePureWeylSymmetricPolynomial
import AdS4CFT3.TwistedABJMQuotientRepeatedDivisibility
/-! # Actual full upper characteristic divides the normalized repeated-lower row

The monic remainder constraint of the reduced upper polynomial
can be strengthened beyond the distinct upper-root branch.
Compose the true original cleared upper polynomial with
X↦ζX, where ζ is the repeated lower anchor. Homogeneity
gives exactly the reduced symmetric polynomial multiplied
by ζ^6, after clearing the common original matter product
numerator via the actual lower row. The full upper
characteristic transforms by ζ^3. Since the original
quotient condition retains every repeated-root multiplicity,
division of the original polynomial implies division of
the normalized polynomial by the full cubic, even if both
nodes are Weyl-degenerate. No injective opposite spectrum
assumption is needed for this stronger genuine certificate. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial

theorem rank_three_scaled_characteristic_comp
    {a:ℂ}(r:Fin 3→ℂ)(y:Fin 3→ℂ)(Y:∀i,y i=a*r i):
    (characteristic y).comp (C a*Polynomial.X)=C (a^3)*characteristic r:=by
  apply Polynomial.funext
  intro w
  rw [eval_comp,eval_mul,eval_C,eval_X,eval_mul,eval_C,characteristic_eval,characteristic_eval]
  simp_rw [Y,←mul_sub]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

theorem edgeNum_scale_exact(Y:Flavors)(a x y:ℂ):edgeNum Y (a*x) (a*y)=a^2*edgeNum Y x y:=by
  unfold edgeNum;ring
theorem edgeDen_scale_exact(Y:Flavors)(a x y:ℂ):edgeDen Y (a*x) (a*y)=a^2*edgeDen Y x y:=by
  unfold edgeDen;ring

theorem rank_three_repeated_lower_scaled_upper_polynomial
    {Y:Flavors}{k:ℕ}{τ a t D M:ℂ}{x:Fin 3→ℂ}
    {i j h:Fin 3}(ne:i≠j)(E:(univ\{i,j}:Finset (Fin 3))={h})
    (Xi:x i=a)(J:x j=a)(H:x h=a*t)(P:a^k*M=D):
    C M*(upperRowPolynomial k τ Y x).comp (C a*Polynomial.X)=
      C (a^6)*(C (τ*(Y 0*Y 1)^3*D)*Polynomial.X^k*
        (homogeneousNumUpperPolynomial Y 1)^2*homogeneousNumUpperPolynomial Y t-
        C M*(homogeneousDenUpperPolynomial Y 1)^2*homogeneousDenUpperPolynomial Y t):=by
  apply Polynomial.funext
  intro w
  rw [eval_mul,eval_C,eval_comp,eval_mul,eval_C,eval_X,actual_upper_polynomial_eval,
    rank_three_product_split _ ne E,rank_three_product_split _ ne E,Xi,J,H]
  have A:edgeNum Y a (a*w)=a^2*edgeNum Y 1 w:=by simpa only [mul_one] using edgeNum_scale_exact Y a 1 w
  have B:edgeDen Y a (a*w)=a^2*edgeDen Y 1 w:=by simpa only [mul_one] using edgeDen_scale_exact Y a 1 w
  rw [A,edgeNum_scale_exact,B,edgeDen_scale_exact,mul_pow]
  unfold homogeneousNumUpperPolynomial homogeneousDenUpperPolynomial
  simp only [eval_mul,eval_sub,eval_C,eval_pow,eval_X,Fintype.card_fin]
  change M*(τ*(a^k*w^k*(Y 0*Y 1)^3)*
      (a^2*edgeNum Y 1 w*(a^2*edgeNum Y 1 w)*(a^2*edgeNum Y t w))-
      (a^2*edgeDen Y 1 w*(a^2*edgeDen Y 1 w)*(a^2*edgeDen Y t w)))=
    a^6*(τ*(Y 0*Y 1)^3*D*w^k*(edgeNum Y 1 w)^2*edgeNum Y t w-
      M*(edgeDen Y 1 w)^2*edgeDen Y t w)
  linear_combination (a^6*τ*(Y 0*Y 1)^3*w^k*(edgeNum Y 1 w)^2*edgeNum Y t w)*P

theorem actual_rank_three_repeated_lower_full_normalized_remainder
    {Y:Flavors}(ny:∀a,Y a≠0)(Bal:balanced Y){k:ℕ}{τ:ℂ}
    (z:CoeffPoint 3)(R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows k τ Y (coefficientMap z)=0)
    {i j h:Fin 3}(ne:i≠j)(eq:lowerTuple z i=lowerTuple z j)
    (E:(univ\{i,j}:Finset (Fin 3))={h}):
    let r:=fun j=>upperTuple z j/lowerTuple z i
    let t:=lowerTuple z h/lowerTuple z i
    rankThreePureWeylUpperPolynomial Y k τ t (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
      %ₘ rankThreeSymmetricCubic (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)=0:=by
  dsimp only
  let x:=lowerTuple z
  let y:=upperTuple z
  let a:=x i
  let t:=x h/a
  let r:=fun j:Fin 3=>y j/a
  let M:=cubicMatterNumerator Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
  let D:=cubicMatterDenominator Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
  let P:=rankThreePureWeylUpperPolynomial Y k τ t (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
  have na:a≠0:=R.1 i
  have X:x h=a*t:=by unfold t;field_simp [na]
  have Yv(v:Fin 3):y v=a*r v:=by unfold r;field_simp [na]
  change rankThreePureWeylUpperPolynomial Y k τ t (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
      %ₘ rankThreeSymmetricCubic (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)=0
  rw [←rank_three_characteristic_symmetric_cubic]
  apply (modByMonic_eq_zero_iff_dvd (characteristic_monic r)).mpr
  have S:=zero_quotient_recovers_original ny Bal z R Q
  have L:a^k*rankThreeRatioMatterProduct Y r=1:=S.1 i
  rw [rank_three_ratio_matter_product_symmetric] at L
  change a^k*(M/D)=1 at L
  have nD:D≠0:=cubic_matter_denominator_nonzero (fun v=>R.2.2 i v)
  have DM:a^k*M=D:=by
    rw [←mul_div_assoc] at L
    simpa only [one_mul] using (div_eq_iff nD).mp L
  have Row:C M*(upperRowPolynomial k τ Y x).comp (C a*Polynomial.X)=C (a^6)*P:=by
    exact rank_three_repeated_lower_scaled_upper_polynomial ne E rfl eq.symm X DM
  obtain ⟨w,Hw⟩:=(quotient_zero_full_original_divisibility ny Bal z Q).2
  have Div:characteristic r∣(upperRowPolynomial k τ Y x).comp (C a*Polynomial.X):=by
    refine ⟨C (a^3)*w.comp (C a*Polynomial.X),?_⟩
    rw [Hw,mul_comp,rank_three_scaled_characteristic_comp r y Yv]
    ring
  have H2:characteristic r∣C (a^6)*P:=by
    rw [←Row]
    exact dvd_mul_of_dvd_right Div _
  have I:IsUnit (C (a^6):ℂ[X]):=isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero 6 na))
  exact I.dvd_mul_left.mp H2

#print axioms actual_rank_three_repeated_lower_full_normalized_remainder
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
