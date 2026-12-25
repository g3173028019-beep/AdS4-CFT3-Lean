import AdS4CFT3.TwistedABJMRankOneUniversalNeutralWilsonEndpointSupport
/-! # Exact exterior-winding physical regular ratio formula

Beyond |m|=p one shifted exponent is negative. On every
genuine regular ratio, the original universal signed
center-neutral insertion still equals the Laurent-RATIONAL
expression with integer exponents p+m and p-m, and the
entire regular fiber sum is exact. For m=p+q, q>0, its
denominator is the upper doublet raised to q, with lower
exponent 2p+q. Conversely m=-(p+q) gives a lower-doublet
denominator with upper exponent 2p+q. One simple
opposite-chiral zero produces an exact order-q pole
normalization after clearing only its vanishing factor.
No singular physical root is added to the actual sum:
these identities hold on the regular branch, and
provide the analytic obstruction for extending it across
the true omitted divisor. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
variable {k:ℕ}{τ:ℂ}{Y H:Flavors}

def rankOneUniversalNeutralWilsonSignedTerm(k:ℕ)(Y:Flavors)(p:ℕ)(m b:ℤ)(r:ℂ):ℂ:=
  rankOneNeutralWilsonPrefactor k Y p m*r^(b+2*m)*
    (rankOneLowerLaurentDoublet Y r)^((p:ℤ)+m)*
    (rankOneUpperLaurentDoublet Y r)^((p:ℤ)-m)

theorem rank_one_universal_neutral_wilson_signed_term_regular (L:PhysicalHalfLift Y H){r:ℂ}(nr:r≠0)(R:regular Y r)
    (p:ℕ)(m b:ℤ):
    (matter Y r)^(-m)*r^b*rankOneRatioOrbitalWeight (2*p+1) (rankOneUniversalOddFlux p) k H r=
      rankOneUniversalNeutralWilsonSignedTerm k Y p m b r:=by
  obtain ⟨NL,NU⟩:=rank_one_laurent_doublet_nonzero nr R
  let l:=rankOneLowerLaurentDoublet Y r
  let u:=rankOneUpperLaurentDoublet Y r
  have A:l^p*l^m=l^((p:ℤ)+m):=by rw [←zpow_natCast l p,←zpow_add₀ NL]
  have B:u^p*u^(-m)=u^((p:ℤ)-m):=by rw [←zpow_natCast u p,←zpow_add₀ NU,sub_eq_add_neg]
  rw [rank_one_universal_odd_weight_laurent L nr p,rank_one_matter_inverse_winding_laurent nr m,rank_one_laurent_matter_doublets,mul_pow,mul_pow]
  unfold rankOneUniversalNeutralWilsonSignedTerm rankOneNeutralWilsonPrefactor
  calc
    _= (-(k:ℂ)^4)^p*(Y 0*Y 1)^(-m)*(r^b*r^(2*m))*(l^p*l^m)*(u^p*u^(-m)):=by dsimp only [l,u];ring
    _=_:=by rw [←zpow_add₀ nr,A,B]

theorem rank_one_universal_neutral_wilson_signed_regular_sum {J:Type*}[Fintype J](upper:J→Bool)(d:J→ℤ)
    (hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (p:ℕ)(m:ℤ)(D:∑i:J,d i=(k:ℤ)*m):
    actualAllGenusInsertedIndex (N:=1) (2*p+1) (rankOneUniversalOddFlux p) (rank_one_universal_odd_flux_balanced p)
      ny B H (actualOrbitalMultiTrace (k:=k) (τ:=τ) upper d)=
      (k:ℂ)*∑r:↥(rankOneRegularRatioFinset k τ Y),
        rankOneUniversalNeutralWilsonSignedTerm k Y p m (rankOneMultitraceUpperWinding upper d) r.val:=by
  rw [rank_one_complete_center_neutral_multitrace_fibre_sum upper d hk nt ny B m D]
  have E(r:↥(rankOneRegularRatioFinset k τ Y)):
      (matter Y r.val)^(-m)*r.val^(rankOneMultitraceUpperWinding upper d)*
        rankOneRatioOrbitalWeight (2*p+1) (rankOneUniversalOddFlux p) k H r.val=
      rankOneUniversalNeutralWilsonSignedTerm k Y p m (rankOneMultitraceUpperWinding upper d) r.val:=by
    obtain ⟨R,T⟩:=(rank_one_regular_ratio_mem_iff hk nt Y r.val).mp r.property
    have nr:r.val≠0:=by intro E;rw [E,zero_pow hk.ne',mul_zero] at T;exact zero_ne_one T
    exact rank_one_universal_neutral_wilson_signed_term_regular L nr R p m _
  simp_rw [E]

theorem rank_one_universal_signed_exterior_upper (Y:Flavors)(p q:ℕ)(b:ℤ)(r:ℂ):
    rankOneUniversalNeutralWilsonSignedTerm k Y p ((p:ℤ)+(q:ℤ)) b r=
      rankOneNeutralWilsonPrefactor k Y p ((p:ℤ)+(q:ℤ))*r^(b+2*((p:ℤ)+(q:ℤ)))*
        (rankOneLowerLaurentDoublet Y r)^(2*p+q)/(rankOneUpperLaurentDoublet Y r)^q:=by
  unfold rankOneUniversalNeutralWilsonSignedTerm
  have A:(p:ℤ)+((p:ℤ)+(q:ℤ))=((2*p+q:ℕ):ℤ):=by push_cast;ring
  have B:(p:ℤ)-((p:ℤ)+(q:ℤ))=-(q:ℤ):=by ring
  rw [A,B,zpow_natCast,zpow_neg,zpow_natCast,div_eq_mul_inv]

theorem rank_one_universal_signed_exterior_lower (Y:Flavors)(p q:ℕ)(b:ℤ)(r:ℂ):
    rankOneUniversalNeutralWilsonSignedTerm k Y p (-((p:ℤ)+(q:ℤ))) b r=
      rankOneNeutralWilsonPrefactor k Y p (-((p:ℤ)+(q:ℤ)))*r^(b+2*(-((p:ℤ)+(q:ℤ))))*
        (rankOneUpperLaurentDoublet Y r)^(2*p+q)/(rankOneLowerLaurentDoublet Y r)^q:=by
  unfold rankOneUniversalNeutralWilsonSignedTerm
  have A:(p:ℤ)+(-((p:ℤ)+(q:ℤ)))=-(q:ℤ):=by ring
  have B:(p:ℤ)-(-((p:ℤ)+(q:ℤ)))=((2*p+q:ℕ):ℤ):=by push_cast;ring
  rw [A,B,zpow_neg,zpow_natCast,zpow_natCast,div_eq_mul_inv]
  ring

def rankOneUpperExteriorPoleNormalized(k:ℕ)(Y:Flavors)(p q:ℕ)(b:ℤ)(r:ℂ):ℂ:=
  rankOneNeutralWilsonPrefactor k Y p ((p:ℤ)+(q:ℤ))*r^(b+2*((p:ℤ)+(q:ℤ)))*
    (rankOneLowerLaurentDoublet Y r)^(2*p+q)/(1-Y 3*r)^q

def rankOneLowerExteriorPoleNormalized(k:ℕ)(Y:Flavors)(p q:ℕ)(b:ℤ)(r:ℂ):ℂ:=
  rankOneNeutralWilsonPrefactor k Y p (-((p:ℤ)+(q:ℤ)))*r^(b+2*(-((p:ℤ)+(q:ℤ))))*
    (rankOneUpperLaurentDoublet Y r)^(2*p+q)/(1-Y 1/r)^q

theorem rank_one_upper_exterior_pole_normalization_regular (Y:Flavors){r:ℂ}(nr:r≠0)(R:regular Y r)(p q:ℕ)(b:ℤ):
    (1-Y 2*r)^q*rankOneUniversalNeutralWilsonSignedTerm k Y p ((p:ℤ)+(q:ℤ)) b r=
      rankOneUpperExteriorPoleNormalized k Y p q b r:=by
  have A:1-Y 2*r≠0:=(mul_ne_zero_iff.mp R.1).1
  have B:1-Y 3*r≠0:=(mul_ne_zero_iff.mp R.1).2
  rw [rank_one_universal_signed_exterior_upper,rank_one_upper_laurent_doublet_eq,numerator,mul_pow]
  unfold rankOneUpperExteriorPoleNormalized
  rw [←mul_div_assoc,mul_div_mul_left _ _ (pow_ne_zero q A)]

theorem rank_one_lower_exterior_pole_normalization_regular (Y:Flavors){r:ℂ}(nr:r≠0)(R:regular Y r)(p q:ℕ)(b:ℤ):
    (1-Y 0/r)^q*rankOneUniversalNeutralWilsonSignedTerm k Y p (-((p:ℤ)+(q:ℤ))) b r=
      rankOneLowerExteriorPoleNormalized k Y p q b r:=by
  have Z:rankOneLowerLaurentDoublet Y r≠0:=(rank_one_laurent_doublet_nonzero nr R).1
  rw [rank_one_lower_laurent_doublet_eq] at Z
  obtain ⟨A,B⟩:=mul_ne_zero_iff.mp Z
  rw [rank_one_universal_signed_exterior_lower,rank_one_lower_laurent_doublet_eq,mul_pow]
  unfold rankOneLowerExteriorPoleNormalized
  rw [←mul_div_assoc,mul_div_mul_left _ _ (pow_ne_zero q A)]

theorem rank_one_upper_exterior_simple_pole_normalization_nonzero (hk:0<k)(ny:∀a,Y a≠0){r:ℂ}(nr:r≠0)
    (NL:rankOneLowerLaurentDoublet Y r≠0)(NU:1-Y 3*r≠0)(p q:ℕ)(b:ℤ):
    rankOneUpperExteriorPoleNormalized k Y p q b r≠0:=by
  unfold rankOneUpperExteriorPoleNormalized
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (rank_one_endpoint_prefactor_nonzero hk ny p _)
    (zpow_ne_zero _ nr)) (pow_ne_zero _ NL)) (pow_ne_zero _ NU)

theorem rank_one_lower_exterior_simple_pole_normalization_nonzero (hk:0<k)(ny:∀a,Y a≠0){r:ℂ}(nr:r≠0)
    (NU:rankOneUpperLaurentDoublet Y r≠0)(NL:1-Y 1/r≠0)(p q:ℕ)(b:ℤ):
    rankOneLowerExteriorPoleNormalized k Y p q b r≠0:=by
  unfold rankOneLowerExteriorPoleNormalized
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (rank_one_endpoint_prefactor_nonzero hk ny p _)
    (zpow_ne_zero _ nr)) (pow_ne_zero _ NU)) (pow_ne_zero _ NL)

#print axioms rank_one_universal_neutral_wilson_signed_regular_sum
#print axioms rank_one_upper_exterior_pole_normalization_regular
#print axioms rank_one_lower_exterior_pole_normalization_regular
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
