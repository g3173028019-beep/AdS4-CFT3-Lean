import AdS4CFT3.TwistedABJMPhysicalQuotientResultantPolynomials
import AdS4CFT3.TwistedABJMFullAllGenusQuotientSum

/-! # Actual four separate polynomial Ramond divisors

Each original physical Ramond letter, including its
half-lift sign, is a homogeneous constant times p*q
divided by precisely one linear opposite-node factor.
For lower flavors the constant is -H_a and the factor
Y_a*x-y; for upper flavors the constant is H_a⁻¹ and
the factor Y_a⁻¹*x-y. The complete physical N² divisor
is the actual fixed-size resultant of the monic two
gauge characteristic polynomials. Thus no spectral
root ordering or individual Cartan square-root branch
is needed for the divisor data.
-/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
variable {N:ℕ}{Y H:Flavors}

def actualRamondFlavorScale(Y:Flavors)(a:Fin 4):ℂ:=if a.val<2 then Y a else (Y a)⁻¹

def actualRamondFlavorConstant(H:Flavors)(a:Fin 4):ℂ:=if a.val<2 then -H a else (H a)⁻¹

def actualRamondFlavorResultant(Y:Flavors)(c:CoeffPoint N)(a:Fin 4):ℂ:=
  (monicCoefficientPoly (lowerTuple c)).resultant
    ((monicCoefficientPoly (upperTuple c)).comp (C (actualRamondFlavorScale Y a)*X)) N N

theorem actual_ramond_flavor_resultant_complete_pairs(Y:Flavors)(z:CoeffPoint N)(a:Fin 4):
    actualRamondFlavorResultant Y (coefficientMap z) a=
      ∏i:Fin N,∏j:Fin N,(actualRamondFlavorScale Y a*lowerTuple z i-upperTuple z j):=by
  let c:=actualRamondFlavorScale Y a
  let x:=lowerTuple z
  let y:=upperTuple z
  unfold actualRamondFlavorResultant
  change (monicCoefficientPoly (lowerCoefficients (characteristic x))).resultant
    ((monicCoefficientPoly (lowerCoefficients (characteristic y))).comp (C c*X)) N N=_
  rw [actual_characteristic_coefficient_chart,actual_characteristic_coefficient_chart]
  have D:((characteristic y).comp (C c*X)).natDegree≤N:=by
    calc
      _≤(characteristic y).natDegree*(C c*X).natDegree:=natDegree_comp_le
      _≤N*1:=Nat.mul_le_mul (by simp [characteristic_natDegree])
        (by simpa only [pow_one] using natDegree_C_mul_X_pow_le c 1)
      _=N:=mul_one N
  rw [characteristic_resultant_eq_product_eval x _ N D]
  simp only [eval_comp,eval_mul,eval_C,eval_X,characteristic_eval] <;>rfl

theorem actual_ramond_flavor_pair_nonzero(ny:∀a,Y a≠0){x y:ℂ}
    (nx:x≠0)(R:regular Y (y/x))(a:Fin 4):
    actualRamondFlavorScale Y a*x-y≠0:=by
  have A:=regular_homogeneous_edge nx R
  fin_cases a
  · exact (mul_ne_zero_iff.mp A.2).1
  · exact (mul_ne_zero_iff.mp A.2).2
  · change (Y 2)⁻¹*x-y≠0
    intro E
    apply (mul_ne_zero_iff.mp A.1).1
    change x-Y 2*y=0
    field_simp [ny 2] at E
    linear_combination E
  · change (Y 3)⁻¹*x-y≠0
    intro E
    apply (mul_ne_zero_iff.mp A.1).2
    change x-Y 3*y=0
    field_simp [ny 3] at E
    linear_combination E

theorem actual_ramond_flavor_resultant_nonzero(ny:∀a,Y a≠0){z:CoeffPoint N}
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))(a:Fin 4):
    actualRamondFlavorResultant Y (coefficientMap z) a≠0:=by
  rw [actual_ramond_flavor_resultant_complete_pairs]
  exact prod_ne_zero_iff.mpr (fun i _=>prod_ne_zero_iff.mpr (fun j _=>
    actual_ramond_flavor_pair_nonzero ny (R.1 i) (R.2.2 i j) a))

theorem actual_ramond_homogeneous_pair (L:PhysicalHalfLift Y H)
    {p q x y:ℂ}(P:p^2=x)(Q:q^2=y)(nx:x≠0)(ny:y≠0)
    (R:regular Y (y/x))(a:Fin 4):
    liftedRamond H p q a=actualRamondFlavorConstant H a*(p*q)/(actualRamondFlavorScale Y a*x-y):=by
  have np:p≠0:=fun E=>nx (by rw [←P,E,zero_pow (by decide)])
  have nq:q≠0:=fun E=>ny (by rw [←Q,E,zero_pow (by decide)])
  have ha:=half_lift_nonzero L a
  have D:=actual_ramond_flavor_pair_nonzero (fun b=>by rw [←L.1];exact pow_ne_zero _ (half_lift_nonzero L b)) nx R a
  unfold liftedRamond physicalHalfRatio actualRamondFlavorConstant actualRamondFlavorScale at *
  split_ifs with A
  · have E:1-(H a*(p/q))^2= -(Y a*x-y)/y:=by
      rw [mul_pow,div_pow,L.1,P,Q]
      field_simp [ny] <;>ring
    change (H a*(p/q))/(1-(H a*(p/q))^2)= -H a*(p*q)/(Y a*x-y)
    rw [E]
    field_simp [nq,D,ny]
    rw [←Q]
  · have Ya:Y a≠0:=by rw [←L.1];exact pow_ne_zero _ ha
    have E:1-(H a*(q/p))^2=Y a*((Y a)⁻¹*x-y)/x:=by
      rw [mul_pow,div_pow,L.1,P,Q]
      field_simp [nx,Ya] <;>ring
    change (H a*(q/p))/(1-(H a*(q/p))^2)=(H a)⁻¹*(p*q)/((Y a)⁻¹*x-y)
    rw [E]
    field_simp [np,D,nx,Ya,ha]
    rw [←L.1,←P]
    ring

def actualHalfCartanProduct(p q:Fin N→ℂ):ℂ:=∏i:Fin N,(p i*q i)^N

theorem actual_half_cartan_square (p q x y:Fin N→ℂ)(P:∀i,p i^2=x i)(Q:∀j,q j^2=y j):
    (actualHalfCartanProduct p q)^2=cartanWeight x y:=by
  unfold actualHalfCartanProduct cartanWeight
  rw [←Finset.prod_pow]
  apply prod_congr rfl
  intro i _
  rw [←pow_mul,Nat.mul_comm,pow_mul,mul_pow,P,Q,Fintype.card_fin]

theorem actual_ramond_flavor_lifted_product (L:PhysicalHalfLift Y H){z:CoeffPoint N}
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))(p q:Fin N→ℂ)
    (P:∀i,p i^2=lowerTuple z i)(Q:∀j,q j^2=upperTuple z j)(a:Fin 4):
    liftedMatterProducts H p q a=
      (actualRamondFlavorConstant H a^(N*N)/actualRamondFlavorResultant Y (coefficientMap z) a)*
        actualHalfCartanProduct p q:=by
  unfold liftedMatterProducts
  simp_rw [actual_ramond_homogeneous_pair L (P _) (Q _) (R.1 _) (R.2.1 _) (R.2.2 _ _)]
  rw [actual_ramond_flavor_resultant_complete_pairs]
  unfold actualHalfCartanProduct
  simp only [prod_div_distrib,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←pow_mul,mul_pow]
  rw [←Finset.prod_pow]
  ring

#print axioms actual_ramond_flavor_lifted_product
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
