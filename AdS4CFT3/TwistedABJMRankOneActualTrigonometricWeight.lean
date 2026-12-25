import AdS4CFT3.TwistedABJMRankOneActualFullIndexFibres
/-! # Exact real trigonometric abelian all-genus orbital weight

Write the unit relative gauge ratio r as exp(2πit).
The actual Cartan half-lift is exp(πit); gauge-lift
independence permits its use instead of an arbitrary
chosen square root. For a principal chemical lift the
Ramond letters are i/[2 sin π(θ_a±t)], with the minus sign
for the two first flavor chiralities. The balanced magnetic
condition removes all arbitrary-root phase ambiguity and
gives the precise real sign (-1)^(1−g). The remaining sine
factors carry the signed integral powers g−1+n_a, not
absolute values. This is a closed microscopic finite-rank
formula for every original active ratio, not a saddle
approximation. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

theorem rank_one_ratio_weight_arbitrary_square_root(g:ℕ)(n:Fin 4→ℤ)
    (Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(k:ℕ)(H:Flavors){r s:ℂ}(ns:s≠0)(S:s^2=r):
    rankOneRatioOrbitalWeight g n k H r=
      ((k:ℂ)^2)^((g:ℤ)-1)*∏a:Fin 4,(liftedRamond H 1 s a)^(1-(g:ℤ)-n a):=by
  let q:=rankOneRatioSquareRoot r
  have Q:q^2=s^2:=(rank_one_ratio_square_root_square r).trans S.symm
  let e:=pairGaugeLiftSign 1 1 s q
  have e2:e^2=1:=pairGaugeLiftSign_square rfl Q one_ne_zero ns
  have ne:e≠0:=by intro E;rw [E,zero_pow (by decide)] at e2;exact zero_ne_one e2
  have F(a:Fin 4):liftedRamond H 1 q a=e*liftedRamond H 1 s a:=
    liftedRamond_gaugeLiftSign H rfl Q one_ne_zero ns a
  unfold rankOneRatioOrbitalWeight
  change ((k:ℂ)^2)^((g:ℤ)-1)*∏a:Fin 4,(liftedRamond H 1 q a)^(1-(g:ℤ)-n a)=_
  simp_rw [F,mul_zpow,prod_mul_distrib]
  have E(s:Finset (Fin 4)):(∏a∈s,e^(1-(g:ℤ)-n a))=e^(∑a∈s,(1-(g:ℤ)-n a)):=by
    induction s using Finset.induction_on with
    | empty=>simp
    | insert a s h ih=>rw [prod_insert h,ih,sum_insert h,zpow_add₀ ne]
  rw [E univ,balanced_magnetic_total_exponent g n Bn,square_one_even_integer_power e2,one_mul]

theorem exponential_ramond_sine_letter(z:ℂ):
    Complex.exp (z*I)/(1-(Complex.exp (z*I))^2)=I/(2*Complex.sin z):=by
  let s:=Complex.exp (z*I)
  have ns:s≠0:=Complex.exp_ne_zero _
  have E:1-s^2=(-I)*(2*Complex.sin z)*s:=by
    unfold Complex.sin
    rw [show -z*I=-(z*I) by ring,Complex.exp_neg]
    change 1-s^2=-I*(2*((s⁻¹-s)*I/2))*s
    have M:s⁻¹*s=1:=inv_mul_cancel₀ ns
    calc
      _=s⁻¹*s-s*s:=by rw [M,pow_two]
      _=_:=by ring_nf; rw [Complex.I_sq];ring
  rw [show Complex.exp (z*I)=s from rfl,E]
  calc
    _=1/((-I)*(2*Complex.sin z)):=by
      rw [mul_comm _ s]
      simpa only [mul_one] using (mul_div_mul_left (1:ℂ) ((-I)*(2*Complex.sin z)) ns)
    _=_:=by
      rw [one_div,mul_inv_rev]
      have hi:(-I:ℂ)⁻¹=I:=by
        apply inv_eq_of_mul_eq_one_right
        rw [neg_mul,Complex.I_mul_I,neg_neg]
      rw [hi,div_eq_mul_inv,mul_comm]

def rankOneRelativeAngle(t:ℝ):ℂ:=Complex.exp ((2*Real.pi*t:ℝ)*I)
def rankOneRelativeHalfAngle(t:ℝ):ℂ:=Complex.exp ((Real.pi*t:ℝ)*I)
def rankOneChiralSineArgument(θ:Angles)(t:ℝ)(a:Fin 4):ℝ:=
  Real.pi*(if a.val<2 then θ a-t else θ a+t)

theorem rank_one_relative_half_angle_square(t:ℝ):
    rankOneRelativeHalfAngle t^2=rankOneRelativeAngle t:=by
  unfold rankOneRelativeHalfAngle rankOneRelativeAngle
  rw [←Complex.exp_nat_mul]
  push_cast;congr 1;ring

theorem rank_one_principal_half_ratio_angle(θ:Angles)(t:ℝ)(a:Fin 4):
    physicalHalfRatio (principalHalfFugacity θ) 1 (rankOneRelativeHalfAngle t) a=
      Complex.exp ((rankOneChiralSineArgument θ t a:ℂ)*I):=by
  unfold physicalHalfRatio principalHalfFugacity rankOneRelativeHalfAngle rankOneChiralSineArgument
  split_ifs
  · rw [one_div,←Complex.exp_neg,←Complex.exp_add]
    push_cast
    congr 1;ring
  · rw [div_one,←Complex.exp_add]
    push_cast
    congr 1;ring

theorem rank_one_principal_ramond_sine(θ:Angles)(t:ℝ)(a:Fin 4):
    liftedRamond (principalHalfFugacity θ) 1 (rankOneRelativeHalfAngle t) a=
      I/(2*(Real.sin (rankOneChiralSineArgument θ t a):ℂ)):=by
  unfold liftedRamond
  rw [rank_one_principal_half_ratio_angle,exponential_ramond_sine_letter,←Complex.ofReal_sin]

def rankOneRealTrigonometricWeight(g:ℕ)(n:Fin 4→ℤ)(k:ℕ)(θ:Angles)(t:ℝ):ℝ:=
  ((k:ℝ)^2)^((g:ℤ)-1)*(-1:ℝ)^(1-(g:ℤ))*
    ∏a:Fin 4,(2*Real.sin (rankOneChiralSineArgument θ t a))^((g:ℤ)-1+n a)

theorem rank_one_actual_ratio_weight_trigonometric
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(k:ℕ)(θ:Angles)(t:ℝ):
    rankOneRatioOrbitalWeight g n k (principalHalfFugacity θ) (rankOneRelativeAngle t)=
      (rankOneRealTrigonometricWeight g n k θ t:ℂ):=by
  rw [rank_one_ratio_weight_arbitrary_square_root g n Bn k _ (s:=rankOneRelativeHalfAngle t) (Complex.exp_ne_zero _)
    (rank_one_relative_half_angle_square t)]
  simp only [rank_one_principal_ramond_sine,div_eq_mul_inv,mul_zpow,prod_mul_distrib]
  have F(s:Finset (Fin 4)):(∏a∈s,I^(1-(g:ℤ)-n a))=I^(∑a∈s,(1-(g:ℤ)-n a)):=by
    induction s using Finset.induction_on with
    | empty=>simp
    | insert a s h ih=>rw [prod_insert h,ih,sum_insert h,zpow_add₀ Complex.I_ne_zero]
  rw [F univ,balanced_magnetic_total_exponent g n Bn,zpow_mul,show I^(2:ℤ)=(-1:ℂ) by norm_num [Complex.I_sq]]
  unfold rankOneRealTrigonometricWeight
  push_cast
  simp only [←mul_assoc]
  congr 1
  apply prod_congr rfl
  intro a _
  rw [inv_zpow,←zpow_neg]
  congr 1;ring

#print axioms exponential_ramond_sine_letter
#print axioms rank_one_actual_ratio_weight_trigonometric
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
