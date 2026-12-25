import AdS4CFT3.TwistedABJMRankOneUniversalNeutralWilsonShiftedMoments
import AdS4CFT3.TwistedABJMRankOneExactChiralSupportCount
/-! # Genuine chiral-exclusion correction at the universal neutral Wilson boundary

The regular weight formula with integer shifted exponents
p±m holds also at |m|=p. But neither endpoint permits
blindly including all roots: an excluded opposite-chiral
ratio can have nonzero Laurent value. The true signed
complete original sum equals the all-ratio Laurent moment
sum MINUS the finite correction over distinct forbidden
ratios satisfying τr^k=1. The correction counts each point
once, even when flavors coincide or both doublets vanish.
This formula is exact at both endpoints, in the interior,
and with arbitrary balanced nonzero chemical and nonzero
topological source. No singular vacuum is included in the
actual physical sum. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
variable {k:ℕ}{τ:ℂ}{Y H:Flavors}

def rankOneNeutralForbiddenCorrection(k:ℕ)(τ:ℂ)(Y:Flavors)(p:ℕ)(m b:ℤ):ℂ:=
  ∑r∈rankOneForbiddenActiveRatioCandidates k τ Y,rankOneUniversalNeutralWilsonLaurentTerm k Y p m b r

theorem rank_one_neutral_regular_sum_endpoint {J:Type*}[Fintype J](upper:J→Bool)(d:J→ℤ)
    (hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    {p:ℕ}{m:ℤ}(lo:-(p:ℤ)≤m)(hi:m≤(p:ℤ))(D:∑i:J,d i=(k:ℤ)*m):
    actualAllGenusInsertedIndex (N:=1) (2*p+1) (rankOneUniversalOddFlux p) (rank_one_universal_odd_flux_balanced p)
      ny B H (actualOrbitalMultiTrace (k:=k) (τ:=τ) upper d)=
      (k:ℂ)*∑r∈rankOneRegularRatioFinset k τ Y,
        rankOneUniversalNeutralWilsonLaurentTerm k Y p m (rankOneMultitraceUpperWinding upper d) r:=by
  rw [rank_one_complete_center_neutral_multitrace_fibre_sum upper d hk nt ny B m D]
  have E(r:↥(rankOneRegularRatioFinset k τ Y)):
      (matter Y r.val)^(-m)*r.val^(rankOneMultitraceUpperWinding upper d)*
        rankOneRatioOrbitalWeight (2*p+1) (rankOneUniversalOddFlux p) k H r.val=
      rankOneUniversalNeutralWilsonLaurentTerm k Y p m (rankOneMultitraceUpperWinding upper d) r.val:=by
    obtain ⟨R,T⟩:=(rank_one_regular_ratio_mem_iff hk nt Y r.val).mp r.property
    have nr:r.val≠0:=by intro E;rw [E,zero_pow hk.ne',mul_zero] at T;exact zero_ne_one T
    exact rank_one_universal_neutral_wilson_regular_weight L nr R lo hi
  simp_rw [E]
  rw [Finset.sum_coe_sort]

theorem rank_one_regular_sum_add_excluded (hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0)(f:ℂ→ℂ):
    (∑r∈rankOneRegularRatioFinset k τ Y,f r)+(∑r∈rankOneForbiddenActiveRatioCandidates k τ Y,f r)=
      ∑r∈nthRootsFinset k τ⁻¹,f r:=by
  rw [rank_one_regular_ratio_finset_sdiff ny,rank_one_forbidden_candidate_intersection hk nt]
  let S:=nthRootsFinset k τ⁻¹
  let T:=rankOneForbiddenRatios Y
  have D:Disjoint (S\T) (S∩T):=by
    apply Finset.disjoint_left.mpr
    intro r r1 r2
    exact (mem_sdiff.mp r1).2 (mem_inter.mp r2).2
  have E:(S\T)∪(S∩T)=S:=by ext r;by_cases H:r∈T <;>simp [H]
  rw [←sum_union D,E]

theorem rank_one_neutral_all_ratio_laurent_with_actual_correction {J:Type*}[Fintype J](upper:J→Bool)(d:J→ℤ)
    (hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    {p:ℕ}{m:ℤ}(lo:-(p:ℤ)≤m)(hi:m≤(p:ℤ))(D:∑i:J,d i=(k:ℤ)*m):
    actualAllGenusInsertedIndex (N:=1) (2*p+1) (rankOneUniversalOddFlux p) (rank_one_universal_odd_flux_balanced p)
      ny B H (actualOrbitalMultiTrace (k:=k) (τ:=τ) upper d)=
      (k:ℂ)*((∑r∈nthRootsFinset k τ⁻¹,
        rankOneUniversalNeutralWilsonLaurentTerm k Y p m (rankOneMultitraceUpperWinding upper d) r)-
        rankOneNeutralForbiddenCorrection k τ Y p m (rankOneMultitraceUpperWinding upper d)):=by
  rw [rank_one_neutral_regular_sum_endpoint upper d hk nt ny B L lo hi D]
  unfold rankOneNeutralForbiddenCorrection
  rw [←rank_one_regular_sum_add_excluded hk nt ny]
  ring

theorem rank_one_neutral_all_ratio_moment_sum (hk:0<k)(nt:τ≠0)(Y:Flavors)(p:ℕ)(m b:ℤ):
    (∑r∈nthRootsFinset k τ⁻¹,rankOneUniversalNeutralWilsonLaurentTerm k Y p m b r)=
      rankOneNeutralWilsonPrefactor k Y p m*
        (∑i∈range (2*rankOneNeutralLowerPower p m+1),∑j∈range (2*rankOneNeutralUpperPower p m+1),
          rankOneNeutralWilsonCoefficient Y p m i j*rankOneFullRatioMoment k τ ((j:ℤ)-(i:ℤ)+b+2*m)):=by
  rw [←Finset.sum_coe_sort]
  have R(r:↥(nthRootsFinset k τ⁻¹)):r.val≠0:=by
    intro E
    have T:r.val^k=τ⁻¹:=(mem_nthRootsFinset hk _).mp r.property
    rw [E,zero_pow hk.ne'] at T
    exact (inv_ne_zero nt) T.symm
  simp_rw [fun r:↥(nthRootsFinset k τ⁻¹)=>rank_one_neutral_wilson_laurent_term_expansion (k:=k) Y (R r) p m b]
  rw [←mul_sum]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b' _
  rw [←mul_sum]
  rfl

theorem rank_one_neutral_exact_corrected_full_moments {J:Type*}[Fintype J](upper:J→Bool)(d:J→ℤ)
    (hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    {p:ℕ}{m:ℤ}(lo:-(p:ℤ)≤m)(hi:m≤(p:ℤ))(D:∑i:J,d i=(k:ℤ)*m):
    actualAllGenusInsertedIndex (N:=1) (2*p+1) (rankOneUniversalOddFlux p) (rank_one_universal_odd_flux_balanced p)
      ny B H (actualOrbitalMultiTrace (k:=k) (τ:=τ) upper d)=
      (k:ℂ)*rankOneNeutralWilsonPrefactor k Y p m*
        (∑i∈range (2*rankOneNeutralLowerPower p m+1),∑j∈range (2*rankOneNeutralUpperPower p m+1),
          rankOneNeutralWilsonCoefficient Y p m i j*
            rankOneFullRatioMoment k τ ((j:ℤ)-(i:ℤ)+rankOneMultitraceUpperWinding upper d+2*m))-
      (k:ℂ)*rankOneNeutralForbiddenCorrection k τ Y p m (rankOneMultitraceUpperWinding upper d):=by
  rw [rank_one_neutral_all_ratio_laurent_with_actual_correction upper d hk nt ny B L lo hi D,
    rank_one_neutral_all_ratio_moment_sum hk nt]
  ring

theorem rank_one_neutral_strict_forbidden_correction_zero (hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0)
    {p:ℕ}{m b:ℤ}(lo:-(p:ℤ)<m)(hi:m<(p:ℤ)):
    rankOneNeutralForbiddenCorrection k τ Y p m b=0:=by
  unfold rankOneNeutralForbiddenCorrection
  apply sum_eq_zero
  intro r R
  rw [rank_one_forbidden_candidate_intersection hk nt,mem_inter] at R
  have nr:r≠0:=by
    intro E
    have T:r^k=τ⁻¹:=(mem_nthRootsFinset hk _).mp R.1
    rw [E,zero_pow hk.ne'] at T
    exact (inv_ne_zero nt) T.symm
  exact rank_one_universal_neutral_wilson_zero_extension ny nr
    (fun reg=>((rank_one_regular_iff_not_forbidden ny r).mp reg) R.2) lo hi

#print axioms rank_one_neutral_exact_corrected_full_moments
#print axioms rank_one_neutral_strict_forbidden_correction_zero
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
