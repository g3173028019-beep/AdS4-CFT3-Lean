import AdS4CFT3.TwistedABJMRankOneUniversalNeutralWilsonLaurent
/-! # Exact higher center-neutral abelian Wilson moment cutoff

For total winding km with |m|<p, the physical full Laurent
term has lower power p+m, upper power p−m and initial
relative winding b+2m. The doublet coefficient moments are
therefore shifted by j−i+b+2m. Although the lower and upper
degrees depend on m, the entire winding interval remains
[b−2p,b+2p] exactly, independent of m. For k>2p+|b| the
actual complete finite-index moments therefore select only
j−i+b+2m=0, and any relative winding |b|>2p vanishes.
This is an exact finite-level physical all-original-orbit
selection rule, not a rank-changing asymptotic statement. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
variable {k:ℕ}{τ:ℂ}{Y H:Flavors}

def rankOneNeutralWilsonPrefactor(k:ℕ)(Y:Flavors)(p:ℕ)(m:ℤ):ℂ:=(-(k:ℂ)^4)^p*(Y 0*Y 1)^(-m)

def rankOneNeutralWilsonCoefficient(Y:Flavors)(p:ℕ)(m:ℤ)(i j:ℕ):ℂ:=
  (rankOneLowerMatterPolynomial Y^(rankOneNeutralLowerPower p m)).coeff i*
    (rankOneUpperMatterPolynomial Y^(rankOneNeutralUpperPower p m)).coeff j

theorem rank_one_neutral_wilson_laurent_term_expansion(Y:Flavors){r:ℂ}(nr:r≠0)(p:ℕ)(m b:ℤ):
    rankOneUniversalNeutralWilsonLaurentTerm k Y p m b r=
      rankOneNeutralWilsonPrefactor k Y p m*
        ∑i∈range (2*rankOneNeutralLowerPower p m+1),∑j∈range (2*rankOneNeutralUpperPower p m+1),
          rankOneNeutralWilsonCoefficient Y p m i j*r^((j:ℤ)-(i:ℤ)+b+2*m):=by
  let l:=rankOneNeutralLowerPower p m
  let u:=rankOneNeutralUpperPower p m
  unfold rankOneUniversalNeutralWilsonLaurentTerm rankOneNeutralWilsonPrefactor rankOneNeutralWilsonCoefficient
  rw [show rankOneLowerLaurentDoublet Y r^l=(rankOneLowerMatterPolynomial Y^l).eval r⁻¹ by simp [rankOneLowerLaurentDoublet],
    show rankOneUpperLaurentDoublet Y r^u=(rankOneUpperMatterPolynomial Y^u).eval r by simp [rankOneUpperLaurentDoublet]]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_iff.mpr (rank_one_lower_polynomial_power_degree Y l)),
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_iff.mpr (rank_one_upper_polynomial_power_degree Y u))]
  simp only [mul_sum,sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have E:(r⁻¹)^i*r^j=r^((j:ℤ)-(i:ℤ)):=by
    rw [inv_pow,zpow_sub₀ nr,zpow_natCast,zpow_natCast,div_eq_mul_inv,mul_comm]
  have F:r^((j:ℤ)-(i:ℤ)+b+2*m)=(r⁻¹)^i*r^j*r^(b+2*m):=by
    rw [add_assoc,zpow_add₀ nr,←E]
  rw [F]
  ring

theorem rank_one_neutral_wilson_full_double_moment_formula {J:Type*}[Fintype J](upper:J→Bool)(d:J→ℤ)
    (hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    {p:ℕ}{m:ℤ}(lo:-(p:ℤ)<m)(hi:m<(p:ℤ))(D:∑i:J,d i=(k:ℤ)*m):
    actualAllGenusInsertedIndex (N:=1) (2*p+1) (rankOneUniversalOddFlux p) (rank_one_universal_odd_flux_balanced p)
      ny B H (actualOrbitalMultiTrace (k:=k) (τ:=τ) upper d)=
      (k:ℂ)*rankOneNeutralWilsonPrefactor k Y p m*
        (∑i∈range (2*rankOneNeutralLowerPower p m+1),∑j∈range (2*rankOneNeutralUpperPower p m+1),
          rankOneNeutralWilsonCoefficient Y p m i j*
            rankOneFullRatioMoment k τ ((j:ℤ)-(i:ℤ)+rankOneMultitraceUpperWinding upper d+2*m)):=by
  rw [rank_one_universal_neutral_wilson_all_ratio_sum upper d hk nt ny B L lo hi D]
  have R(r:↥(nthRootsFinset k τ⁻¹)):r.val≠0:=by
    intro E
    have T:r.val^k=τ⁻¹:=(mem_nthRootsFinset hk _).mp r.property
    rw [E,zero_pow hk.ne'] at T
    exact (inv_ne_zero nt) T.symm
  simp_rw [fun r:↥(nthRootsFinset k τ⁻¹)=>rank_one_neutral_wilson_laurent_term_expansion (k:=k) Y (R r) p m (rankOneMultitraceUpperWinding upper d)]
  rw [←mul_sum,←mul_assoc]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [←mul_sum]
  rfl

theorem rank_one_neutral_wilson_shifted_winding_interval {p:ℕ}{m b:ℤ}(lo:-(p:ℤ)≤m)(hi:m≤(p:ℤ))
    {i j:ℕ}(I:i∈range (2*rankOneNeutralLowerPower p m+1))(J:j∈range (2*rankOneNeutralUpperPower p m+1)):
    b-2*(p:ℤ)≤(j:ℤ)-(i:ℤ)+b+2*m ∧ (j:ℤ)-(i:ℤ)+b+2*m≤b+2*(p:ℤ):=by
  have A:=rank_one_neutral_lower_power_cast lo
  have B:=rank_one_neutral_upper_power_cast hi
  have I':i<2*rankOneNeutralLowerPower p m+1:=mem_range.mp I
  have J':j<2*rankOneNeutralUpperPower p m+1:=mem_range.mp J
  omega

theorem rank_one_neutral_wilson_shifted_moment_high_level {p:ℕ}{m b:ℤ}(lo:-(p:ℤ)≤m)(hi:m≤(p:ℤ))
    (hk:2*p+b.natAbs<k)(nt:τ≠0){i j:ℕ}(I:i∈range (2*rankOneNeutralLowerPower p m+1))(J:j∈range (2*rankOneNeutralUpperPower p m+1)):
    rankOneFullRatioMoment k τ ((j:ℤ)-(i:ℤ)+b+2*m)=if (j:ℤ)-(i:ℤ)+b+2*m=0 then (k:ℂ) else 0:=by
  have kp:0<k:=by omega
  split_ifs with E
  · rw [E,rank_one_full_ratio_moment_zero kp nt]
  · apply rank_one_full_ratio_moment_vanishes kp
    intro D
    have T:=Int.natAbs_le_of_dvd_ne_zero D E
    rw [Int.natAbs_natCast] at T
    obtain ⟨L,U⟩:=rank_one_neutral_wilson_shifted_winding_interval (b:=b) lo hi I J
    omega

theorem rank_one_neutral_wilson_large_relative_winding_zero {J:Type*}[Fintype J](upper:J→Bool)(d:J→ℤ)
    (nt:τ≠0)(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    {p:ℕ}{m:ℤ}(lo:-(p:ℤ)<m)(hi:m<(p:ℤ))(D:∑i:J,d i=(k:ℤ)*m)
    (W:2*p<(rankOneMultitraceUpperWinding upper d).natAbs)
    (hk:2*p+(rankOneMultitraceUpperWinding upper d).natAbs<k):
    actualAllGenusInsertedIndex (N:=1) (2*p+1) (rankOneUniversalOddFlux p) (rank_one_universal_odd_flux_balanced p)
      ny B H (actualOrbitalMultiTrace (k:=k) (τ:=τ) upper d)=0:=by
  rw [rank_one_neutral_wilson_full_double_moment_formula upper d (by omega) nt ny B L lo hi D]
  have E(i:ℕ)(I:i∈range (2*rankOneNeutralLowerPower p m+1)):
      (∑j∈range (2*rankOneNeutralUpperPower p m+1),rankOneNeutralWilsonCoefficient Y p m i j*
        rankOneFullRatioMoment k τ ((j:ℤ)-(i:ℤ)+rankOneMultitraceUpperWinding upper d+2*m))=0:=by
    apply sum_eq_zero
    intro j J
    rw [rank_one_neutral_wilson_shifted_moment_high_level lo.le hi.le hk nt I J]
    have E:(j:ℤ)-(i:ℤ)+rankOneMultitraceUpperWinding upper d+2*m≠0:=by
      intro Z
      obtain ⟨L,U⟩:=rank_one_neutral_wilson_shifted_winding_interval (b:=rankOneMultitraceUpperWinding upper d) lo.le hi.le I J
      omega
    simp [E]
  rw [sum_eq_zero E,mul_zero]

#print axioms rank_one_neutral_wilson_full_double_moment_formula
#print axioms rank_one_neutral_wilson_large_relative_winding_zero
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
