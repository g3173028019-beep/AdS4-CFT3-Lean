import AdS4CFT3.TwistedABJMRankThreeHalfTurnPairedFlavorCubic
/-! # Physical exclusion of the antipodal repeated-lower singleton

For the unit-modulus balanced paired flavors (a,b,-1/a,-1/b),
assume a regular rank-three quotient zero at k=τ=1 with lower
roots x,x,-x. The true opposite characteristic is the monic
cubic derived in the preceding module. The singleton equation
forces P²=-1, where P is the genuine matter product, and Cartan
plus the cubic constant coefficient give P ab=-1, hence P=ab.
The two repeated-root slope sum evaluates exactly to

  2 - (a-b)²/[2(a+b)] (1/P - P/(ab)).

When P=ab and a,b are unit, its second term is purely imaginary:
complex conjugation negates it, so the real part of the true
slope sum is 2. The original repeated-row multiplicity demands
slope sum k=1. This contradiction excludes the entire genuine
antipodal-root configuration in this physical subfamily,
including all opposite multiplicities and zero/nonzero Qdet.
No claim for t≠-1 or arbitrary Y follows. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial

def halfTurnSlopeMoment(a b P c:ℂ):ℂ:=
  cubicLetterSlopeNumerator (P-(a+b)) (a*b+P*(a+b)) (P*(a*b)) c/
    cubicLetterProduct (P-(a+b)) (a*b+P*(a+b)) (P*(a*b)) c

theorem half_turn_slope_pair {a b P:ℂ}(ha:a≠0)(hb:b≠0)(hP:P≠0)(hS:a+b≠0):
    halfTurnSlopeMoment a b P a⁻¹-halfTurnSlopeMoment a b P (-a⁻¹)=
      1-(a-b)/(2*(a+b))*(a/P+P/a):=by
  have L1:cubicLetterProduct (P-(a+b)) (a*b+P*(a+b)) (P*(a*b)) a⁻¹=2*(a+b)/a:=by
    unfold cubicLetterProduct
    field_simp [ha] <;>ring
  have L2:cubicLetterProduct (P-(a+b)) (a*b+P*(a+b)) (P*(a*b)) (-a⁻¹)=2*P*(a+b)/a^2:=by
    unfold cubicLetterProduct
    field_simp [ha] <;>ring
  unfold halfTurnSlopeMoment cubicLetterSlopeNumerator
  rw [L1,L2]
  field_simp [ha,hP,hS] <;>ring

theorem half_turn_symmetric_slope_formula {a b P:ℂ}(ha:a≠0)(hb:b≠0)(hP:P≠0)(hS:a+b≠0):
    cubicSlopeSum (halfTurnFlavor a b) (P-(a+b)) (a*b+P*(a+b)) (P*(a*b))=
      2-(a-b)^2/(2*(a+b))*(1/P-P/(a*b)):=by
  have Ea:=half_turn_slope_pair ha hb hP hS
  have Eb:=half_turn_slope_pair hb ha hP (show b+a≠0 by rw [add_comm];exact hS)
  have E(c:ℂ):halfTurnSlopeMoment b a P c=halfTurnSlopeMoment a b P c:=by
    unfold halfTurnSlopeMoment
    rw [show b+a=a+b by ring,show b*a=a*b by ring]
  rw [E,E,show b+a=a+b by ring] at Eb
  change halfTurnSlopeMoment a b P a⁻¹+halfTurnSlopeMoment a b P b⁻¹-
    halfTurnSlopeMoment a b P (-a⁻¹)-halfTurnSlopeMoment a b P (-b⁻¹)=_
  calc
    _=(halfTurnSlopeMoment a b P a⁻¹-halfTurnSlopeMoment a b P (-a⁻¹))+
      (halfTurnSlopeMoment a b P b⁻¹-halfTurnSlopeMoment a b P (-b⁻¹)):=by ring
    _=_:=by rw [Ea,Eb];field_simp [ha,hb,hP,hS] <;>ring

theorem half_turn_slope_correction_imaginary {a b:ℂ}(Ua:‖a‖=1)(Ub:‖b‖=1)(hS:a+b≠0):
    let f:=(a-b)^2/(2*(a+b))*(1/(a*b)-1)
    conj f= -f:=by
  dsimp only
  have ha:a≠0:=by intro E;rw [E,norm_zero] at Ua;exact zero_ne_one Ua
  have hb:b≠0:=by intro E;rw [E,norm_zero] at Ub;exact zero_ne_one Ub
  have EA:conj a=a⁻¹:=(Complex.inv_eq_conj Ua).symm
  have EB:conj b=b⁻¹:=(Complex.inv_eq_conj Ub).symm
  have hA:a*b≠0:=mul_ne_zero ha hb
  have S:a⁻¹+b⁻¹=(a+b)/(a*b):=by field_simp [ha,hb] <;>ring
  have D:a⁻¹-b⁻¹=-(a-b)/(a*b):=by field_simp [ha,hb] <;>ring
  have P:a⁻¹*b⁻¹=(a*b)⁻¹:=by rw [mul_inv_rev,mul_comm a⁻¹]
  simp only [map_mul,map_div₀,map_sub,map_add,map_pow,map_one,map_ofNat,EA,EB]
  rw [S,D,P,one_div,inv_inv]
  have H:(-(a-b)/(a*b))^2/(2*((a+b)/(a*b)))=(a-b)^2/(2*(a+b))/(a*b):=by
    field_simp [ha,hb,hS] <;>ring
  rw [H,div_eq_mul_inv,one_div]
  have A:(a*b)⁻¹*(a*b-1)= -(1/(a*b)-1):=by field_simp [ha,hb] <;>ring
  rw [mul_assoc,A]
  ring

theorem half_turn_reduced_lower_product_square {a b:ℂ}(ha:a≠0)(hb:b≠0)(r:Fin 3→ℂ)
    (D:RankThreeRepeatedLowerReduced (halfTurnFlavor a b) 1 1 (-1) r):
    (rankThreeRatioMatterProduct (halfTurnFlavor a b) r)^2= -1:=by
  let Y:=halfTurnFlavor a b
  let P:=rankThreeRatioMatterProduct Y r
  have E:(∏j:Fin 3,matter Y (r j/(-1)))=P⁻¹:=by
    simp_rw [div_neg,div_one,show ∀j:Fin 3,matter Y (-(r j))=(matter Y (r j))⁻¹ from
      fun j=>half_turn_flavor_matter_neg ha hb (r j),prod_inv_distrib]
    rfl
  have nP:P≠0:=prod_ne_zero_iff.mpr (fun j _=>torus_matter_nz Y (r j) (D.firstRegular j) (half_turn_flavor_nonzero ha hb))
  have F:=D.lowerSingleton
  rw [pow_one,E] at F
  have W:=congrArg (fun z:ℂ=>z*P) F
  change ((-1:ℂ)*P⁻¹)*P=P*P at W
  rw [mul_assoc,inv_mul_cancel₀ nP,mul_one,←pow_two] at W
  exact W.symm

theorem half_turn_paired_lower_reduced_with_remainder_impossible {a b:ℂ}(Ua:‖a‖=1)(Ub:‖b‖=1)
    (r:Fin 3→ℂ)(D:RankThreeRepeatedLowerReduced (halfTurnFlavor a b) 1 1 (-1) r)
    (V:rankThreePureWeylUpperPolynomial (halfTurnFlavor a b) 1 1 (-1)
      (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)%ₘ
        rankThreeSymmetricCubic (ratioSymmOne r) (ratioSymmTwo r) (ratioSymmThree r)=0):False:=by
  have ha:a≠0:=by intro E;rw [E,norm_zero] at Ua;exact zero_ne_one Ua
  have hb:b≠0:=by intro E;rw [E,norm_zero] at Ub;exact zero_ne_one Ub
  let Y:=halfTurnFlavor a b
  let P:=rankThreeRatioMatterProduct Y r
  obtain ⟨E1,E2,E3⟩:=half_turn_actual_opposite_moments ha hb r D.firstRegular V
  change ratioSymmOne r=P-(a+b) at E1
  change ratioSymmTwo r=a*b+P*(a+b) at E2
  change ratioSymmThree r=P*(a*b) at E3
  obtain ⟨Cartan,Slope,_⟩:=rank_three_level_one_reduced_symmetric_moment (half_turn_flavor_nonzero ha hb) D
  have PA:P*(a*b)=-1:=E3.symm.trans Cartan.symm
  have PP:P^2=-1:=half_turn_reduced_lower_product_square ha hb r D
  have nP:P≠0:=by intro E;rw [E,zero_pow (by decide)] at PP;exact (neg_ne_zero.mpr one_ne_zero) PP.symm
  have PE:P=a*b:=mul_left_cancel₀ nP (by rw [←pow_two,PP,PA])
  have hS:a+b≠0:=by
    intro Z
    have NZ:(characteristic r).eval a≠0:=by
      rw [characteristic_eval]
      exact prod_ne_zero_iff.mpr (fun i _=>sub_ne_zero.mpr (half_turn_flavor_regular_avoidance ha hb (D.firstRegular i)).1.symm)
    have C:=half_turn_actual_opposite_characteristic ha hb r D.firstRegular V
    rw [C] at NZ
    apply NZ
    simp [halfTurnOppositeCubic,halfTurnPlus,halfTurnMinus,Z]
  rw [E1,E2,E3,half_turn_symmetric_slope_formula ha hb nP hS,PE,
    div_self (mul_ne_zero ha hb)] at Slope
  let f:=(a-b)^2/(2*(a+b))*(1/(a*b)-1)
  have F:f=1:=by change 2-f=1 at Slope;linear_combination -Slope
  have K:conj f= -f:=half_turn_slope_correction_imaginary Ua Ub hS
  rw [F,map_one] at K
  norm_num at K

theorem half_turn_actual_repeated_lower_singleton_excluded {a b:ℂ}(Ua:‖a‖=1)(Ub:‖b‖=1)
    (z:CoeffPoint 3)(R:configurationRegular (halfTurnFlavor a b) (lowerTuple z) (upperTuple z))
    (Q:quotientRows 1 1 (halfTurnFlavor a b) (coefficientMap z)=0)
    {i j h:Fin 3}(ne:i≠j)(eq:lowerTuple z i=lowerTuple z j)(E:(univ\{i,j}:Finset (Fin 3))={h}):
    lowerTuple z h/lowerTuple z i≠ -1:=by
  intro T
  have ha:a≠0:=by intro E;rw [E,norm_zero] at Ua;exact zero_ne_one Ua
  have hb:b≠0:=by intro E;rw [E,norm_zero] at Ub;exact zero_ne_one Ub
  have D:=actual_rank_three_repeated_lower_reduced (half_turn_flavor_nonzero ha hb) (half_turn_flavor_balanced ha hb) z R Q ne eq E
  have V:=actual_rank_three_repeated_lower_full_normalized_remainder (half_turn_flavor_nonzero ha hb) (half_turn_flavor_balanced ha hb) z R Q ne eq E
  dsimp only at V
  rw [T] at D V
  exact half_turn_paired_lower_reduced_with_remainder_impossible Ua Ub _ D V

#print axioms half_turn_slope_correction_imaginary
#print axioms half_turn_actual_repeated_lower_singleton_excluded
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
