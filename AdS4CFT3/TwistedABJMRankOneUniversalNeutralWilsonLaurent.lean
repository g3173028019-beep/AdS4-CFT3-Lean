import AdS4CFT3.TwistedABJMRankOneUniversalRelativeWilsonMoments
/-! # Actual universal rank-one center-neutral nonzero winding Laurent extension

Let the original multitrace total winding be D=k m, and
b its total upper winding. At universal g=2p+1,n=−p,
the true rank-one insertion factor is M(r)^(-m) r^b.
For the real original lower and upper doublet polynomials
L(r⁻¹),U(r), the exact matter factor is
 M=Y₀Y₁ U/(r² L).
Thus when |m|<p, the actual regular orbital term equals
 (−k⁴)^p (Y₀Y₁)^(-m) r^(b+2m) L(r⁻¹)^(p+m) U(r)^(p−m).
Both integer shifted powers are strictly positive, so the
finite Laurent extension vanishes at every forbidden
matter ratio, even when the actual support changes. This
extends the exact all-relative-root sum to nonzero integer
center-neutral winding multiples, not just D=0. At the
endpoint |m|=p one shifted exponent can be zero, so no
such zero extension is asserted there. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
variable {k:ℕ}{τ:ℂ}{Y H:Flavors}

def rankOneLowerLaurentDoublet(Y:Flavors)(r:ℂ):ℂ:=(rankOneLowerMatterPolynomial Y).eval r⁻¹

def rankOneUpperLaurentDoublet(Y:Flavors)(r:ℂ):ℂ:=(rankOneUpperMatterPolynomial Y).eval r

theorem rank_one_lower_laurent_doublet_eq(Y:Flavors)(r:ℂ):
    rankOneLowerLaurentDoublet Y r=(1-Y 0/r)*(1-Y 1/r):=by simp [rankOneLowerLaurentDoublet,rankOneLowerMatterPolynomial,div_eq_mul_inv]

theorem rank_one_upper_laurent_doublet_eq(Y:Flavors)(r:ℂ):
    rankOneUpperLaurentDoublet Y r=numerator Y r:=by simp [rankOneUpperLaurentDoublet,rankOneUpperMatterPolynomial,numerator]

theorem rank_one_laurent_matter_doublets(Y:Flavors)(r:ℂ):
    rankOneUniversalLaurentMatter Y r=rankOneLowerLaurentDoublet Y r*rankOneUpperLaurentDoublet Y r:=by
  rw [rank_one_lower_laurent_doublet_eq,rank_one_upper_laurent_doublet_eq]
  unfold rankOneUniversalLaurentMatter numerator
  ring

theorem rank_one_laurent_lower_denominator(Y:Flavors){r:ℂ}(nr:r≠0):
    denominator Y r=r^2*rankOneLowerLaurentDoublet Y r:=by
  rw [rank_one_lower_laurent_doublet_eq]
  unfold denominator
  field_simp [nr] <;>ring

theorem rank_one_laurent_doublet_nonzero {r:ℂ}(nr:r≠0)(R:regular Y r):
    rankOneLowerLaurentDoublet Y r≠0∧rankOneUpperLaurentDoublet Y r≠0:=by
  refine ⟨?_,by rw [rank_one_upper_laurent_doublet_eq];exact R.1⟩
  intro E
  apply R.2
  rw [rank_one_laurent_lower_denominator Y nr,E,mul_zero]

theorem rank_one_matter_inverse_winding_laurent {r:ℂ}(nr:r≠0)(m:ℤ):
    (matter Y r)^(-m)=
      (Y 0*Y 1)^(-m)*r^(2*m)* (rankOneLowerLaurentDoublet Y r)^m*(rankOneUpperLaurentDoublet Y r)^(-m):=by
  unfold matter
  rw [←rank_one_upper_laurent_doublet_eq,rank_one_laurent_lower_denominator Y nr,mul_zpow,div_zpow,mul_zpow]
  simp only [mul_zpow]
  have E:(r^2)^(-m)=(r^((2:ℤ)*m))⁻¹:=by
    rw [show r^2=r^(2:ℤ) by norm_num,←zpow_mul,mul_neg,zpow_neg]
  rw [E,zpow_neg (rankOneLowerLaurentDoublet Y r),div_eq_mul_inv,mul_inv_rev,inv_inv,inv_inv]
  ring

def rankOneNeutralLowerPower(p:ℕ)(m:ℤ):ℕ:=((p:ℤ)+m).toNat

def rankOneNeutralUpperPower(p:ℕ)(m:ℤ):ℕ:=((p:ℤ)-m).toNat

theorem rank_one_neutral_lower_power_cast {p:ℕ}{m:ℤ}(L:-(p:ℤ)≤m):
    (rankOneNeutralLowerPower p m:ℤ)=(p:ℤ)+m:=Int.toNat_of_nonneg (by omega)

theorem rank_one_neutral_upper_power_cast {p:ℕ}{m:ℤ}(U:m≤(p:ℤ)):
    (rankOneNeutralUpperPower p m:ℤ)=(p:ℤ)-m:=Int.toNat_of_nonneg (by omega)

theorem rank_one_neutral_shifted_powers_positive {p:ℕ}{m:ℤ}(L:-(p:ℤ)<m)(U:m<(p:ℤ)):
    0<rankOneNeutralLowerPower p m∧0<rankOneNeutralUpperPower p m:=by
  have E:=rank_one_neutral_lower_power_cast L.le
  have F:=rank_one_neutral_upper_power_cast U.le
  omega

def rankOneUniversalNeutralWilsonLaurentTerm(k:ℕ)(Y:Flavors)(p:ℕ)(m b:ℤ)(r:ℂ):ℂ:=
  (-(k:ℂ)^4)^p*(Y 0*Y 1)^(-m)*r^(b+2*m)*
    (rankOneLowerLaurentDoublet Y r)^(rankOneNeutralLowerPower p m)*
    (rankOneUpperLaurentDoublet Y r)^(rankOneNeutralUpperPower p m)

theorem rank_one_universal_neutral_wilson_regular_weight(L:PhysicalHalfLift Y H){r:ℂ}(nr:r≠0)(R:regular Y r)
    {p:ℕ}{m b:ℤ}(lo:-(p:ℤ)≤m)(hi:m≤(p:ℤ)):
    (matter Y r)^(-m)*r^b*rankOneRatioOrbitalWeight (2*p+1) (rankOneUniversalOddFlux p) k H r=
      rankOneUniversalNeutralWilsonLaurentTerm k Y p m b r:=by
  obtain ⟨NL,NU⟩:=rank_one_laurent_doublet_nonzero nr R
  let l:=rankOneLowerLaurentDoublet Y r
  let u:=rankOneUpperLaurentDoublet Y r
  have A:l^p*l^m=l^(rankOneNeutralLowerPower p m):=by
    rw [←zpow_natCast l p,←zpow_add₀ NL,←rank_one_neutral_lower_power_cast lo,zpow_natCast]
  have B:u^p*u^(-m)=u^(rankOneNeutralUpperPower p m):=by
    rw [←zpow_natCast u p,←zpow_add₀ NU,←sub_eq_add_neg,←rank_one_neutral_upper_power_cast hi,zpow_natCast]
  rw [rank_one_universal_odd_weight_laurent L nr p,rank_one_matter_inverse_winding_laurent nr m,rank_one_laurent_matter_doublets,mul_pow,mul_pow]
  unfold rankOneUniversalNeutralWilsonLaurentTerm
  calc
    _= (-(k:ℂ)^4)^p*(Y 0*Y 1)^(-m)*(r^b*r^(2*m))*(l^p*l^m)*(u^p*u^(-m)):=by dsimp only [l,u];ring
    _=_:=by rw [←zpow_add₀ nr,A,B]

theorem rank_one_universal_neutral_wilson_zero_extension(ny:∀a,Y a≠0){r:ℂ}(nr:r≠0)(R:¬regular Y r)
    {p:ℕ}{m b:ℤ}(lo:-(p:ℤ)<m)(hi:m<(p:ℤ)):
    rankOneUniversalNeutralWilsonLaurentTerm k Y p m b r=0:=by
  have E:=rank_one_universal_laurent_matter_vanishes ny nr R
  rw [rank_one_laurent_matter_doublets] at E
  obtain ⟨lp,up⟩:=rank_one_neutral_shifted_powers_positive lo hi
  unfold rankOneUniversalNeutralWilsonLaurentTerm
  obtain A|A:=mul_eq_zero.mp E
  · rw [A,zero_pow lp.ne',mul_zero,zero_mul]
  · rw [A,zero_pow up.ne',mul_zero]

theorem rank_one_universal_neutral_wilson_all_ratio_sum {J:Type*}[Fintype J](upper:J→Bool)(d:J→ℤ)
    (hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    {p:ℕ}{m:ℤ}(lo:-(p:ℤ)<m)(hi:m<(p:ℤ))(D:∑i:J,d i=(k:ℤ)*m):
    actualAllGenusInsertedIndex (N:=1) (2*p+1) (rankOneUniversalOddFlux p) (rank_one_universal_odd_flux_balanced p)
      ny B H (actualOrbitalMultiTrace (k:=k) (τ:=τ) upper d)=
      (k:ℂ)*∑r:↥(nthRootsFinset k τ⁻¹),rankOneUniversalNeutralWilsonLaurentTerm k Y p m (rankOneMultitraceUpperWinding upper d) r.val:=by
  rw [rank_one_complete_center_neutral_multitrace_fibre_sum upper d hk nt ny B m D]
  have E(r:↥(rankOneRegularRatioFinset k τ Y)):
      (matter Y r.val)^(-m)*r.val^(rankOneMultitraceUpperWinding upper d)*
        rankOneRatioOrbitalWeight (2*p+1) (rankOneUniversalOddFlux p) k H r.val=
      rankOneUniversalNeutralWilsonLaurentTerm k Y p m (rankOneMultitraceUpperWinding upper d) r.val:=by
    obtain ⟨R,T⟩:=(rank_one_regular_ratio_mem_iff hk nt Y r.val).mp r.property
    have nr:r.val≠0:=by intro E;rw [E,zero_pow hk.ne',mul_zero] at T;exact zero_ne_one T
    exact rank_one_universal_neutral_wilson_regular_weight L nr R lo.le hi.le
  simp_rw [E]
  congr 1
  let S:=nthRootsFinset k τ⁻¹
  let f:=rankOneUniversalNeutralWilsonLaurentTerm k Y p m (rankOneMultitraceUpperWinding upper d)
  have S0:rankOneRegularRatioFinset k τ Y=S.filter (regular Y):=rfl
  change (∑r:↥(rankOneRegularRatioFinset k τ Y),f r.val)=∑r:↥S,f r.val
  rw [S0,Finset.sum_coe_sort (S.filter (regular Y)) f,Finset.sum_coe_sort S f,Finset.sum_filter]
  apply sum_congr rfl
  intro r R
  by_cases reg:regular Y r
  · simp [reg]
  · have nr:r≠0:=by
      intro E
      have T:r^k=τ⁻¹:=(mem_nthRootsFinset hk _).mp R
      rw [E,zero_pow hk.ne'] at T
      exact (inv_ne_zero nt) T.symm
    simp [reg,f,rank_one_universal_neutral_wilson_zero_extension ny nr reg lo hi]

#print axioms rank_one_universal_neutral_wilson_regular_weight
#print axioms rank_one_universal_neutral_wilson_all_ratio_sum
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
