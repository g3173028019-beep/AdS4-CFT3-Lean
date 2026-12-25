import AdS4CFT3.TwistedABJMActualAllGenusRationalQuotientWeight

/-! # Literal full signed quotient numerator and denominator polynomials

The four individual physical resultants and exact quotient
Hessian determinant are fixed polynomial expressions in
the actual symmetric coefficients. Expand arbitrary signed
integer powers into numerator/denominator products with
natural exponents. On *every* true active quotient root
all these denominators are nonzero. The resulting complete
signed original physical index is the sum of one explicit
rational function of the genuine monic coefficients.
-/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}
abbrev PhysicalWeightPoly(N:ℕ):=MvPolynomial (CoeffIndex N) ℂ

def actualRamondResultantOver {R:Type*}[CommRing R](s:R)(c:CoeffIndex N→R):R:=
  (monicCoefficientPoly (lowerTuple c)).resultant ((monicCoefficientPoly (upperTuple c)).comp (C s*X)) N N

theorem actual_ramond_resultant_over_map {R S:Type*}[CommRing R][CommRing S]
    (f:R→+*S)(s:R)(c:CoeffIndex N→R):
    f (actualRamondResultantOver s c)=actualRamondResultantOver (f s) (f∘c):=by
  unfold actualRamondResultantOver
  rw [←resultant_map_map,Polynomial.map_comp,Polynomial.map_mul,map_C,map_X,
    monicCoefficientPoly_map,monicCoefficientPoly_map] <;>rfl

def actualRamondFlavorResultantPolynomial(N:ℕ)(Y:Flavors)(a:Fin 4):PhysicalWeightPoly N:=
  actualRamondResultantOver (MvPolynomial.C (actualRamondFlavorScale Y a)) MvPolynomial.X

theorem actual_ramond_resultant_polynomial_eval(Y:Flavors)(c:CoeffPoint N)(a:Fin 4):
    MvPolynomial.eval c (actualRamondFlavorResultantPolynomial N Y a)=actualRamondFlavorResultant Y c a:=by
  unfold actualRamondFlavorResultantPolynomial
  rw [actual_ramond_resultant_over_map (MvPolynomial.eval c)]
  have E:(MvPolynomial.eval c : PhysicalWeightPoly N→+*ℂ) ∘ MvPolynomial.X=c:=
    funext (fun u=>MvPolynomial.eval_X (f:=c) u)
  rw [E,MvPolynomial.eval_C]
  rfl

def actualGaugeQuotientNumeratorPolynomial(N k:ℕ)(τ:ℂ)(Y:Flavors):PhysicalWeightPoly N:=
  MvPolynomial.C ((Y 0*Y 1)^(N*N))*quotientDeterminantPolynomial N k τ Y

def actualGaugeQuotientDenominatorPolynomial(N:ℕ)(Y:Flavors):PhysicalWeightPoly N:=
  (actualRamondFlavorResultantPolynomial N Y 0*actualRamondFlavorResultantPolynomial N Y 1)^2

def actualRamondQuotientNumeratorPolynomial(N:ℕ)(H:Flavors)(a:Fin 4):PhysicalWeightPoly N:=
  MvPolynomial.C (actualRamondFlavorConstant H a^(N*N))

def signedQuotientPowerNum {R:Type*}[CommRing R](p q:R)(m:ℤ):R:=p^m.toNat*q^(-m).toNat
def signedQuotientPowerDen {R:Type*}[CommRing R](p q:R)(m:ℤ):R:=q^m.toNat*p^(-m).toNat

theorem signed_quotient_power_num_nonzero {F:Type*}[Field F]{p q:F}(np:p≠0)(nq:q≠0)(m:ℤ):
    signedQuotientPowerNum p q m≠0:=mul_ne_zero (pow_ne_zero _ np) (pow_ne_zero _ nq)

theorem signed_quotient_power_den_nonzero {F:Type*}[Field F]{p q:F}(np:p≠0)(nq:q≠0)(m:ℤ):
    signedQuotientPowerDen p q m≠0:=mul_ne_zero (pow_ne_zero _ nq) (pow_ne_zero _ np)

theorem signed_quotient_power_ratio {F:Type*}[Field F](p q:F)(m:ℤ):
    signedQuotientPowerNum p q m/signedQuotientPowerDen p q m=(p/q)^m:=by
  unfold signedQuotientPowerNum signedQuotientPowerDen
  by_cases H:0≤m
  · have O:(-m).toNat=0:=Int.toNat_eq_zero.mpr (by omega)
    simp only [O,pow_zero,mul_one]
    rw [←div_pow,←zpow_natCast,Int.toNat_of_nonneg H]
  · have J:0≤ -m:=by omega
    have O:m.toNat=0:=Int.toNat_eq_zero.mpr (by omega)
    simp only [O,pow_zero,one_mul]
    rw [←div_pow,←zpow_natCast,Int.toNat_of_nonneg J,zpow_neg,←inv_zpow,inv_div]

theorem signed_quotient_power_num_eval(c:CoeffPoint N)(A B:PhysicalWeightPoly N)(m:ℤ):
    MvPolynomial.eval c (signedQuotientPowerNum A B m)=
      signedQuotientPowerNum (MvPolynomial.eval c A) (MvPolynomial.eval c B) m:=by
  simp [signedQuotientPowerNum]
theorem signed_quotient_power_den_eval(c:CoeffPoint N)(A B:PhysicalWeightPoly N)(m:ℤ):
    MvPolynomial.eval c (signedQuotientPowerDen A B m)=
      signedQuotientPowerDen (MvPolynomial.eval c A) (MvPolynomial.eval c B) m:=by
  simp [signedQuotientPowerDen]

def actualSignedQuotientNumerator(N k:ℕ)(τ:ℂ)(Y H:Flavors)(g:ℕ)(n:Fin 4→ℤ):PhysicalWeightPoly N:=
  signedQuotientPowerNum (actualGaugeQuotientNumeratorPolynomial N k τ Y)
    (actualGaugeQuotientDenominatorPolynomial N Y) ((g:ℤ)-1)*
    ∏a:Fin 4,signedQuotientPowerNum (actualRamondQuotientNumeratorPolynomial N H a)
      (actualRamondFlavorResultantPolynomial N Y a) (1-(g:ℤ)-n a)

def actualSignedQuotientDenominator(N k:ℕ)(τ:ℂ)(Y H:Flavors)(g:ℕ)(n:Fin 4→ℤ):PhysicalWeightPoly N:=
  signedQuotientPowerDen (actualGaugeQuotientNumeratorPolynomial N k τ Y)
    (actualGaugeQuotientDenominatorPolynomial N Y) ((g:ℤ)-1)*
    ∏a:Fin 4,signedQuotientPowerDen (actualRamondQuotientNumeratorPolynomial N H a)
      (actualRamondFlavorResultantPolynomial N Y a) (1-(g:ℤ)-n a)

theorem actual_signed_quotient_polynomial_ratio (c:CoeffPoint N)(g:ℕ)(n:Fin 4→ℤ):
    MvPolynomial.eval c (actualSignedQuotientNumerator N k τ Y H g n)/
      MvPolynomial.eval c (actualSignedQuotientDenominator N k τ Y H g n)=
      actualAllGenusRationalQuotientWeight g n k τ Y H c:=by
  unfold actualSignedQuotientNumerator actualSignedQuotientDenominator
  simp only [map_mul,map_prod,signed_quotient_power_num_eval,signed_quotient_power_den_eval]
  rw [mul_div_mul_comm,←prod_div_distrib,signed_quotient_power_ratio]
  simp_rw [signed_quotient_power_ratio]
  unfold actualGaugeQuotientNumeratorPolynomial actualGaugeQuotientDenominatorPolynomial actualRamondQuotientNumeratorPolynomial
  simp only [map_mul,MvPolynomial.eval_C,quotient_determinant_polynomial_eval,map_pow,actual_ramond_resultant_polynomial_eval]
  rfl

theorem actual_signed_quotient_polynomial_den_nonzero(ny:∀a,Y a≠0)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(c:ActiveQuotientPoint N k τ Y):
    MvPolynomial.eval c.val (actualSignedQuotientDenominator N k τ Y H g n)≠0:=by
  obtain ⟨z,E⟩:=activeQuotient_realized ny B c
  have R:=z.property.1.2.2.1
  have Z(a:Fin 4):actualRamondFlavorResultant Y c.val a≠0:=by
    rw [←E]
    exact actual_ramond_flavor_resultant_nonzero ny R a
  have ConstNZ (a : Fin 4) : actualRamondFlavorConstant H a≠0 := by
    unfold actualRamondFlavorConstant
    split_ifs
    · exact neg_ne_zero.mpr (half_lift_nonzero HL a)
    · exact inv_ne_zero (half_lift_nonzero HL a)
  unfold actualSignedQuotientDenominator
  simp only [map_mul,map_prod,signed_quotient_power_den_eval]
  refine mul_ne_zero (signed_quotient_power_den_nonzero ?_ ?_ _) (prod_ne_zero_iff.mpr (fun a _=>signed_quotient_power_den_nonzero ?_ ?_ _))
  · simp only [actualGaugeQuotientNumeratorPolynomial,map_mul,MvPolynomial.eval_C,quotient_determinant_polynomial_eval]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (ny 0) (ny 1))) c.property.2
  · simp only [actualGaugeQuotientDenominatorPolynomial,map_pow,map_mul,actual_ramond_resultant_polynomial_eval]
    exact pow_ne_zero _ (mul_ne_zero (Z 0) (Z 1))
  · simp only [actualRamondQuotientNumeratorPolynomial,MvPolynomial.eval_C]
    exact pow_ne_zero _ (ConstNZ _)
  · rw [actual_ramond_resultant_polynomial_eval]
    exact Z _

theorem actual_full_signed_index_polynomial_ratio(ny:∀a,Y a≠0)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    letI:Fintype (ActiveQuotientPoint N k τ Y):=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ Y)
    originalActiveAllGenusIndex g n Bn N k τ ny B H=
      ∑c:ActiveQuotientPoint N k τ Y,
        MvPolynomial.eval c.val (actualSignedQuotientNumerator N k τ Y H g n)/
        MvPolynomial.eval c.val (actualSignedQuotientDenominator N k τ Y H g n):=by
  letI:Fintype (ActiveQuotientPoint N k τ Y):=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ Y)
  rw [actual_all_genus_signed_index_rational_quotient ny B HL g n Bn]
  exact sum_congr rfl (fun c _=>(actual_signed_quotient_polynomial_ratio c.val g n).symm)

#print axioms actual_signed_quotient_polynomial_den_nonzero
#print axioms actual_full_signed_index_polynomial_ratio
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
