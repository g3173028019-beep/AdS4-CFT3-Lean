import AdS4CFT3.TwistedABJMRankThreeReducedNonzeroWeightIdealEquivalence
/-! # Exact cancellation of the antipodal singleton in a paired-flavor Weyl branch

Consider the balanced physical flavor family Y=(a,b,-1/a,-1/b).
The microscopic matter factor is M(r)=(r+a)(r+b)/[(r-a)(r-b)],
so M(-r)=1/M(r). At rank three and k=τ=1, a repeated lower
pair with remaining normalized lower ratio t=-1 has opposite
row polynomial with a common factor of the two matter quadratics.
The actual full opposite characteristic cubic is coprime to
that factor because the matter links are regular. Cancelling it
therefore retains ALL opposite root multiplicities, not just a
set of distinct pointwise equations. The remaining monic cubic
is exactly X(X+a)(X+b)-P(X-a)(X-b), with P=∏ M(r_j).
This is a new explicit physical subfamily reduction, not an
exclusion of arbitrary pure-Weyl boundaries. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial

def halfTurnFlavor(a b:ℂ):Flavors:=![a,b,-a⁻¹,-b⁻¹]

theorem half_turn_flavor_nonzero {a b:ℂ}(ha:a≠0)(hb:b≠0):∀i,halfTurnFlavor a b i≠0:=by
  intro i
  fin_cases i <;>simp [halfTurnFlavor,ha,hb]

theorem half_turn_flavor_balanced {a b:ℂ}(ha:a≠0)(hb:b≠0):balanced (halfTurnFlavor a b):=by
  unfold balanced
  rw [Fin.prod_univ_four]
  simp [halfTurnFlavor]
  field_simp [ha,hb]

theorem half_turn_flavor_numerator_scale {a b:ℂ}(ha:a≠0)(hb:b≠0)(r:ℂ):
    (a*b)*numerator (halfTurnFlavor a b) r=(r+a)*(r+b):=by
  simp [numerator,halfTurnFlavor]
  field_simp [ha,hb] <;>ring

theorem half_turn_flavor_denominator (a b r:ℂ):
    denominator (halfTurnFlavor a b) r=(r-a)*(r-b):=by
  simp [denominator,halfTurnFlavor]
  ring

theorem half_turn_flavor_matter {a b:ℂ}(ha:a≠0)(hb:b≠0)(r:ℂ):
    matter (halfTurnFlavor a b) r=((r+a)*(r+b))/((r-a)*(r-b)):=by
  unfold matter
  change (a*b)*(numerator (halfTurnFlavor a b) r/denominator (halfTurnFlavor a b) r)=_
  rw [←mul_div_assoc,half_turn_flavor_numerator_scale ha hb,half_turn_flavor_denominator]

theorem half_turn_flavor_matter_neg {a b:ℂ}(ha:a≠0)(hb:b≠0)(r:ℂ):
    matter (halfTurnFlavor a b) (-r)=(matter (halfTurnFlavor a b) r)⁻¹:=by
  rw [half_turn_flavor_matter ha hb,half_turn_flavor_matter ha hb,inv_div]
  congr 1 <;>ring

theorem half_turn_flavor_regular_avoidance {a b r:ℂ}(ha:a≠0)(hb:b≠0)
    (R:regular (halfTurnFlavor a b) r):r≠a∧r≠b∧r≠-a∧r≠-b:=by
  have D:=R.2
  rw [half_turn_flavor_denominator] at D
  have N:(r+a)*(r+b)≠0:=by
    rw [←half_turn_flavor_numerator_scale ha hb]
    exact mul_ne_zero (mul_ne_zero ha hb) R.1
  refine ⟨?_,?_,?_,?_⟩
  · intro E;apply D;rw [E,sub_self,zero_mul]
  · intro E;apply D;rw [E,sub_self,mul_zero]
  · intro E;apply N;rw [E,neg_add_cancel,zero_mul]
  · intro E;apply N;rw [E,neg_add_cancel,mul_zero]

def halfTurnPlus(a b:ℂ):ℂ[X]:=(X+C a)*(X+C b)
def halfTurnMinus(a b:ℂ):ℂ[X]:=(X-C a)*(X-C b)
def halfTurnOppositeCubic(a b P:ℂ):ℂ[X]:=X*halfTurnPlus a b-C P*halfTurnMinus a b

theorem half_turn_opposite_cubic_expanded(a b P:ℂ):
    halfTurnOppositeCubic a b P=rankThreeSymmetricCubic (P-(a+b)) (a*b+P*(a+b)) (P*(a*b)):=by
  unfold halfTurnOppositeCubic halfTurnPlus halfTurnMinus rankThreeSymmetricCubic
  simp only [map_add,map_mul,map_sub]
  ring

theorem half_turn_opposite_cubic_degree(a b P:ℂ):(halfTurnOppositeCubic a b P).natDegree=3:=by
  rw [half_turn_opposite_cubic_expanded]
  unfold rankThreeSymmetricCubic
  compute_degree!

theorem half_turn_opposite_cubic_monic(a b P:ℂ):(halfTurnOppositeCubic a b P).Monic:=by
  apply monic_of_natDegree_le_of_coeff_eq_one 3 (half_turn_opposite_cubic_degree a b P).le
  rw [half_turn_opposite_cubic_expanded]
  have F(s1 s2 s3:ℂ):(rankThreeSymmetricCubic s1 s2 s3).coeff 3=1:=by
    simp [rankThreeSymmetricCubic,coeff_C_mul,coeff_X_pow]
  exact F _ _ _

theorem half_turn_homogeneous_numerator_one {a b:ℂ}(ha:a≠0)(hb:b≠0):
    C (a*b)*homogeneousNumUpperPolynomial (halfTurnFlavor a b) 1=halfTurnPlus a b:=by
  apply Polynomial.funext
  intro r
  simp [homogeneousNumUpperPolynomial,halfTurnPlus,halfTurnFlavor]
  field_simp [ha,hb] <;>ring

theorem half_turn_homogeneous_numerator_neg {a b:ℂ}(ha:a≠0)(hb:b≠0):
    C (a*b)*homogeneousNumUpperPolynomial (halfTurnFlavor a b) (-1)=halfTurnMinus a b:=by
  apply Polynomial.funext
  intro r
  simp [homogeneousNumUpperPolynomial,halfTurnMinus,halfTurnFlavor]
  field_simp [ha,hb] <;>ring

theorem half_turn_homogeneous_denominator_one(a b:ℂ):
    homogeneousDenUpperPolynomial (halfTurnFlavor a b) 1=halfTurnMinus a b:=by
  unfold homogeneousDenUpperPolynomial halfTurnMinus
  change (C (a*1)-X)*(C (b*1)-X)=_
  simp only [mul_one]
  ring

theorem half_turn_homogeneous_denominator_neg(a b:ℂ):
    homogeneousDenUpperPolynomial (halfTurnFlavor a b) (-1)=halfTurnPlus a b:=by
  unfold homogeneousDenUpperPolynomial halfTurnPlus
  change (C (a*(-1))-X)*(C (b*(-1))-X)=_
  simp only [mul_neg,mul_one,map_neg]
  ring

theorem half_turn_opposite_factor_core {a b M D:ℂ}(ha:a≠0)(hb:b≠0)(nD:D≠0):
    let Y:=halfTurnFlavor a b
    C ((a*b)^3*D)*X*(homogeneousNumUpperPolynomial Y 1)^2*homogeneousNumUpperPolynomial Y (-1)-
       C M*(homogeneousDenUpperPolynomial Y 1)^2*homogeneousDenUpperPolynomial Y (-1)=
      (halfTurnPlus a b*halfTurnMinus a b)*(C D*halfTurnOppositeCubic a b (M/D)):=by
  dsimp only
  let Y:=halfTurnFlavor a b
  let N1:=homogeneousNumUpperPolynomial Y 1
  let N2:=homogeneousNumUpperPolynomial Y (-1)
  let D1:=homogeneousDenUpperPolynomial Y 1
  let D2:=homogeneousDenUpperPolynomial Y (-1)
  have E:C D*C (M/D)=C M:=by
    rw [←map_mul]
    congr 1
    field_simp [nD]
  change C ((a*b)^3*D)*X*N1^2*N2-C M*D1^2*D2=_
  calc
    _=C D*X*(C (a*b)*N1)^2*(C (a*b)*N2)-C M*D1^2*D2:=by
      simp only [map_mul,map_pow]
      ring
    _=C D*X*(halfTurnPlus a b)^2*halfTurnMinus a b-C M*(halfTurnMinus a b)^2*halfTurnPlus a b:=by
      rw [show C (a*b)*N1=halfTurnPlus a b from half_turn_homogeneous_numerator_one ha hb,
        show C (a*b)*N2=halfTurnMinus a b from half_turn_homogeneous_numerator_neg ha hb,
        show D1=halfTurnMinus a b from half_turn_homogeneous_denominator_one a b,
        show D2=halfTurnPlus a b from half_turn_homogeneous_denominator_neg a b]
    _=_:=by rw [←E];unfold halfTurnOppositeCubic;ring

theorem half_turn_actual_opposite_polynomial_factor {a b:ℂ}(ha:a≠0)(hb:b≠0)(s1 s2 s3:ℂ)
    (nD:cubicMatterDenominator (halfTurnFlavor a b) s1 s2 s3≠0):
    let Y:=halfTurnFlavor a b
    let M:=cubicMatterNumerator Y s1 s2 s3
    let D:=cubicMatterDenominator Y s1 s2 s3
    rankThreePureWeylUpperPolynomial Y 1 1 (-1) s1 s2 s3=
      (halfTurnPlus a b*halfTurnMinus a b)*(C D*halfTurnOppositeCubic a b (M/D)):=by
  dsimp only
  unfold rankThreePureWeylUpperPolynomial
  simp only [one_mul,pow_one]
  exact half_turn_opposite_factor_core ha hb nD

theorem half_turn_characteristic_coprime {a b:ℂ}(ha:a≠0)(hb:b≠0)(r:Fin 3→ℂ)
    (R:∀j,regular (halfTurnFlavor a b) (r j)):
    IsCoprime (characteristic r) (halfTurnPlus a b*halfTurnMinus a b):=by
  have E(i:Fin 3):r i≠a∧r i≠b∧r i≠-a∧r i≠-b:=half_turn_flavor_regular_avoidance ha hb (R i)
  have Cop(c:ℂ)(h:∀i,r i≠c):IsCoprime (characteristic r) (X-C c):=by
    rw [characteristic,Fin.prod_univ_three]
    have H(i:Fin 3):IsCoprime (X-C (r i)) (X-C c):=
      isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (h i)).isUnit
    exact ((H 0).mul_left (H 1)).mul_left (H 2)
  unfold halfTurnPlus halfTurnMinus
  rw [show (X+C a:ℂ[X])=X-C (-a) by simp,show (X+C b:ℂ[X])=X-C (-b) by simp]
  exact ((Cop (-a) (fun i=>(E i).2.2.1)).mul_right (Cop (-b) (fun i=>(E i).2.2.2))).mul_right
    ((Cop a (fun i=>(E i).1)).mul_right (Cop b (fun i=>(E i).2.1)))

theorem half_turn_actual_opposite_characteristic {a b:ℂ}(ha:a≠0)(hb:b≠0)(r:Fin 3→ℂ)
    (R:∀j,regular (halfTurnFlavor a b) (r j))
    (V:rankThreePureWeylUpperPolynomial (halfTurnFlavor a b) 1 1 (-1)
      (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)%ₘ
        rankThreeSymmetricCubic (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)=0):
    characteristic r=halfTurnOppositeCubic a b (rankThreeRatioMatterProduct (halfTurnFlavor a b) r):=by
  let Y:=halfTurnFlavor a b
  let M:=cubicMatterNumerator Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
  let D:=cubicMatterDenominator Y (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)
  let P:=M/D
  have nD:D≠0:=cubic_matter_denominator_nonzero R
  have E:rankThreeRatioMatterProduct Y r=P:=rank_three_ratio_matter_product_symmetric Y r
  rw [←rank_three_characteristic_symmetric_cubic] at V
  have F:characteristic r∣rankThreePureWeylUpperPolynomial Y 1 1 (-1) (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r):=
    (modByMonic_eq_zero_iff_dvd (characteristic_monic r)).mp V
  rw [half_turn_actual_opposite_polynomial_factor ha hb _ _ _ nD] at F
  have H:characteristic r∣C D*halfTurnOppositeCubic a b P:=(half_turn_characteristic_coprime ha hb r R).dvd_of_dvd_mul_left F
  have H':characteristic r∣C D⁻¹*(C D*halfTurnOppositeCubic a b P):=dvd_mul_of_dvd_right H _
  rw [←mul_assoc,←map_mul,inv_mul_cancel₀ nD,map_one,one_mul] at H'
  have K:=eq_of_monic_of_dvd_of_natDegree_le (characteristic_monic r) (half_turn_opposite_cubic_monic a b P) H'
    (by rw [half_turn_opposite_cubic_degree,characteristic_natDegree,Fintype.card_fin])
  change characteristic r=halfTurnOppositeCubic a b (rankThreeRatioMatterProduct Y r)
  rw [E]
  exact K.symm

theorem half_turn_actual_opposite_moments {a b:ℂ}(ha:a≠0)(hb:b≠0)(r:Fin 3→ℂ)
    (R:∀j,regular (halfTurnFlavor a b) (r j))
    (V:rankThreePureWeylUpperPolynomial (halfTurnFlavor a b) 1 1 (-1)
      (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)%ₘ
        rankThreeSymmetricCubic (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)=0):
    let P:=rankThreeRatioMatterProduct (halfTurnFlavor a b) r
    ratioSymmOne r=P-(a+b)∧ratioSymmTwo r=a*b+P*(a+b)∧ratioSymmThree r=P*(a*b):=by
  dsimp only
  have E:=half_turn_actual_opposite_characteristic ha hb r R V
  rw [rank_three_characteristic_symmetric_cubic,half_turn_opposite_cubic_expanded] at E
  have F:=congrArg (lowerCoefficients (N:=3)) E
  rw [rank_three_cubic_lowerCoefficients,rank_three_cubic_lowerCoefficients] at F
  have E1:=congrFun F 2
  have E2:=congrFun F 1
  have E3:=congrFun F 0
  change -(ratioSymmOne r)=-(rankThreeRatioMatterProduct (halfTurnFlavor a b) r-(a+b)) at E1
  change -(ratioSymmThree r)=-(rankThreeRatioMatterProduct (halfTurnFlavor a b) r*(a*b)) at E3
  exact ⟨neg_injective E1,by simpa using E2,neg_injective E3⟩

#print axioms half_turn_actual_opposite_characteristic
#print axioms half_turn_actual_opposite_moments
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
