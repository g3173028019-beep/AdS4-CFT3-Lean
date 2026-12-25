import AdS4CFT3.TwistedABJMRankOneUniversalNeutralWilsonBoundaryCorrection
/-! # Exact endpoint chiral support of the excluded Wilson correction

At m=+p, the upper exponent vanishes and the lower exponent
is 2p. For p>0 the missing terms with nonzero Laurent
value are precisely actual upper-chiral resonant ratios
where the LOWER doublet does not vanish. At m=-p the
roles reverse. Coincident cross-chiral zeros contribute
nothing. This exact support identifies the obstruction to
extending the strict-range winding selection to |m|=p:
when high level and large relative winding make the
all-ratio moment vanish, the physical answer is minus
the actual correction, which is nonzero if its surviving
support is a singleton. No phase assumptions required. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
variable {k:ℕ}{τ:ℂ}{Y H:Flavors}

def rankOnePositiveEndpointCorrectionSupport(k:ℕ)(τ:ℂ)(Y:Flavors):Finset ℂ:=
  (rankOneForbiddenActiveRatioCandidates k τ Y).filter (fun r=>rankOneLowerLaurentDoublet Y r≠0)

def rankOneNegativeEndpointCorrectionSupport(k:ℕ)(τ:ℂ)(Y:Flavors):Finset ℂ:=
  (rankOneForbiddenActiveRatioCandidates k τ Y).filter (fun r=>rankOneUpperLaurentDoublet Y r≠0)

theorem rank_one_endpoint_plus_powers(p:ℕ):
    rankOneNeutralLowerPower p (p:ℤ)=2*p∧rankOneNeutralUpperPower p (p:ℤ)=0:=by
  unfold rankOneNeutralLowerPower rankOneNeutralUpperPower
  omega

theorem rank_one_endpoint_minus_powers(p:ℕ):
    rankOneNeutralLowerPower p (-(p:ℤ))=0∧rankOneNeutralUpperPower p (-(p:ℤ))=2*p:=by
  unfold rankOneNeutralLowerPower rankOneNeutralUpperPower
  omega

theorem rank_one_endpoint_plus_term(k:ℕ)(Y:Flavors)(p:ℕ)(b:ℤ)(r:ℂ):
    rankOneUniversalNeutralWilsonLaurentTerm k Y p (p:ℤ) b r=
      rankOneNeutralWilsonPrefactor k Y p (p:ℤ)*r^(b+2*(p:ℤ))*(rankOneLowerLaurentDoublet Y r)^(2*p):=by
  unfold rankOneUniversalNeutralWilsonLaurentTerm rankOneNeutralWilsonPrefactor
  rw [(rank_one_endpoint_plus_powers p).1,(rank_one_endpoint_plus_powers p).2,pow_zero,mul_one]

theorem rank_one_endpoint_minus_term(k:ℕ)(Y:Flavors)(p:ℕ)(b:ℤ)(r:ℂ):
    rankOneUniversalNeutralWilsonLaurentTerm k Y p (-(p:ℤ)) b r=
      rankOneNeutralWilsonPrefactor k Y p (-(p:ℤ))*r^(b-2*(p:ℤ))*(rankOneUpperLaurentDoublet Y r)^(2*p):=by
  unfold rankOneUniversalNeutralWilsonLaurentTerm rankOneNeutralWilsonPrefactor
  rw [(rank_one_endpoint_minus_powers p).1,(rank_one_endpoint_minus_powers p).2,pow_zero,mul_one,mul_neg,←sub_eq_add_neg]

theorem rank_one_forbidden_candidate_nonzero (hk:0<k)(nt:τ≠0){r:ℂ}
    (R:r∈rankOneForbiddenActiveRatioCandidates k τ Y):r≠0:=by
  rw [rank_one_forbidden_candidate_intersection hk nt,mem_inter] at R
  intro E
  have T:r^k=τ⁻¹:=(mem_nthRootsFinset hk _).mp R.1
  rw [E,zero_pow hk.ne'] at T
  exact (inv_ne_zero nt) T.symm

theorem rank_one_forbidden_candidate_is_chiral_zero (hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0){r:ℂ}
    (R:r∈rankOneForbiddenActiveRatioCandidates k τ Y):
    rankOneLowerLaurentDoublet Y r=0∨rankOneUpperLaurentDoublet Y r=0:=by
  rw [rank_one_forbidden_candidate_intersection hk nt,mem_inter] at R
  have nr:r≠0:=by
    intro E
    have T:r^k=τ⁻¹:=(mem_nthRootsFinset hk _).mp R.1
    rw [E,zero_pow hk.ne'] at T
    exact (inv_ne_zero nt) T.symm
  have nreg:¬regular Y r:=fun reg=>((rank_one_regular_iff_not_forbidden ny r).mp reg) R.2
  have E:=rank_one_universal_laurent_matter_vanishes ny nr nreg
  rw [rank_one_laurent_matter_doublets] at E
  exact mul_eq_zero.mp E

theorem rank_one_endpoint_prefactor_nonzero (hk:0<k)(ny:∀a,Y a≠0)(p:ℕ)(m:ℤ):
    rankOneNeutralWilsonPrefactor k Y p m≠0:=by
  unfold rankOneNeutralWilsonPrefactor
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero _ (Nat.cast_ne_zero.mpr hk.ne'))))
    (zpow_ne_zero _ (mul_ne_zero (ny 0) (ny 1)))

theorem rank_one_endpoint_plus_correction_support_nonzero (hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0)
    {p:ℕ}(hp:0<p)(b:ℤ){r:ℂ}(R:r∈rankOneForbiddenActiveRatioCandidates k τ Y):
    rankOneUniversalNeutralWilsonLaurentTerm k Y p (p:ℤ) b r≠0↔r∈rankOnePositiveEndpointCorrectionSupport k τ Y:=by
  rw [rank_one_endpoint_plus_term,rankOnePositiveEndpointCorrectionSupport,mem_filter]
  have nr:=rank_one_forbidden_candidate_nonzero hk nt R
  have E:=rank_one_endpoint_prefactor_nonzero hk ny p (p:ℤ)
  constructor
  · intro H
    refine ⟨R,?_⟩
    intro Z
    apply H
    rw [Z,zero_pow (by omega:2*p≠0),mul_zero]
  · rintro ⟨_,H⟩
    exact mul_ne_zero (mul_ne_zero E (zpow_ne_zero _ nr)) (pow_ne_zero _ H)

theorem rank_one_endpoint_minus_correction_support_nonzero (hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0)
    {p:ℕ}(hp:0<p)(b:ℤ){r:ℂ}(R:r∈rankOneForbiddenActiveRatioCandidates k τ Y):
    rankOneUniversalNeutralWilsonLaurentTerm k Y p (-(p:ℤ)) b r≠0↔r∈rankOneNegativeEndpointCorrectionSupport k τ Y:=by
  rw [rank_one_endpoint_minus_term,rankOneNegativeEndpointCorrectionSupport,mem_filter]
  have nr:=rank_one_forbidden_candidate_nonzero hk nt R
  have E:=rank_one_endpoint_prefactor_nonzero hk ny p (-(p:ℤ))
  constructor
  · intro H
    refine ⟨R,?_⟩
    intro Z
    apply H
    rw [Z,zero_pow (by omega:2*p≠0),mul_zero]
  · rintro ⟨_,H⟩
    exact mul_ne_zero (mul_ne_zero E (zpow_ne_zero _ nr)) (pow_ne_zero _ H)

theorem rank_one_endpoint_plus_support_opposite_chiral (hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0){r:ℂ}
    (R:r∈rankOnePositiveEndpointCorrectionSupport k τ Y):
    rankOneUpperLaurentDoublet Y r=0∧rankOneLowerLaurentDoublet Y r≠0:=by
  obtain ⟨R,NL⟩:=mem_filter.mp R
  exact ⟨(rank_one_forbidden_candidate_is_chiral_zero hk nt ny R).resolve_left NL,NL⟩

theorem rank_one_endpoint_minus_support_opposite_chiral (hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0){r:ℂ}
    (R:r∈rankOneNegativeEndpointCorrectionSupport k τ Y):
    rankOneLowerLaurentDoublet Y r=0∧rankOneUpperLaurentDoublet Y r≠0:=by
  obtain ⟨R,NU⟩:=mem_filter.mp R
  exact ⟨(rank_one_forbidden_candidate_is_chiral_zero hk nt ny R).resolve_right NU,NU⟩

theorem rank_one_endpoint_plus_correction_sum (hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0){p:ℕ}(hp:0<p)(b:ℤ):
    rankOneNeutralForbiddenCorrection k τ Y p (p:ℤ) b=
      ∑r∈rankOnePositiveEndpointCorrectionSupport k τ Y,rankOneUniversalNeutralWilsonLaurentTerm k Y p (p:ℤ) b r:=by
  unfold rankOneNeutralForbiddenCorrection
  symm
  apply sum_subset (filter_subset _ _)
  intro r R N
  by_contra H
  exact N ((rank_one_endpoint_plus_correction_support_nonzero hk nt ny hp b R).mp H)

theorem rank_one_endpoint_minus_correction_sum (hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0){p:ℕ}(hp:0<p)(b:ℤ):
    rankOneNeutralForbiddenCorrection k τ Y p (-(p:ℤ)) b=
      ∑r∈rankOneNegativeEndpointCorrectionSupport k τ Y,rankOneUniversalNeutralWilsonLaurentTerm k Y p (-(p:ℤ)) b r:=by
  unfold rankOneNeutralForbiddenCorrection
  symm
  apply sum_subset (filter_subset _ _)
  intro r R N
  by_contra H
  exact N ((rank_one_endpoint_minus_correction_support_nonzero hk nt ny hp b R).mp H)

theorem rank_one_neutral_large_winding_actual_correction {J:Type*}[Fintype J](upper:J→Bool)(d:J→ℤ)
    (nt:τ≠0)(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    {p:ℕ}{m:ℤ}(lo:-(p:ℤ)≤m)(hi:m≤(p:ℤ))(D:∑i:J,d i=(k:ℤ)*m)
    (W:2*p<(rankOneMultitraceUpperWinding upper d).natAbs)
    (hk:2*p+(rankOneMultitraceUpperWinding upper d).natAbs<k):
    actualAllGenusInsertedIndex (N:=1) (2*p+1) (rankOneUniversalOddFlux p) (rank_one_universal_odd_flux_balanced p)
      ny B H (actualOrbitalMultiTrace (k:=k) (τ:=τ) upper d)=
      -(k:ℂ)*rankOneNeutralForbiddenCorrection k τ Y p m (rankOneMultitraceUpperWinding upper d):=by
  rw [rank_one_neutral_exact_corrected_full_moments upper d (by omega) nt ny B L lo hi D]
  have E(i:ℕ)(I:i∈range (2*rankOneNeutralLowerPower p m+1)):
      (∑j∈range (2*rankOneNeutralUpperPower p m+1),rankOneNeutralWilsonCoefficient Y p m i j*
        rankOneFullRatioMoment k τ ((j:ℤ)-(i:ℤ)+rankOneMultitraceUpperWinding upper d+2*m))=0:=by
    apply sum_eq_zero
    intro j J
    rw [rank_one_neutral_wilson_shifted_moment_high_level lo hi hk nt I J]
    have E:(j:ℤ)-(i:ℤ)+rankOneMultitraceUpperWinding upper d+2*m≠0:=by
      intro Z
      obtain ⟨L,U⟩:=rank_one_neutral_wilson_shifted_winding_interval (b:=rankOneMultitraceUpperWinding upper d) lo hi I J
      omega
    simp [E]
  rw [sum_eq_zero E,mul_zero]
  ring

theorem rank_one_positive_endpoint_singleton_nonzero {J:Type*}[Fintype J](upper:J→Bool)(d:J→ℤ)
    (nt:τ≠0)(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    {p:ℕ}(hp:0<p)(D:∑i:J,d i=(k:ℤ)*(p:ℤ))
    (W:2*p<(rankOneMultitraceUpperWinding upper d).natAbs)
    (hk:2*p+(rankOneMultitraceUpperWinding upper d).natAbs<k)
    {r:ℂ}(S:rankOnePositiveEndpointCorrectionSupport k τ Y={r}):
    actualAllGenusInsertedIndex (N:=1) (2*p+1) (rankOneUniversalOddFlux p) (rank_one_universal_odd_flux_balanced p)
      ny B H (actualOrbitalMultiTrace (k:=k) (τ:=τ) upper d)≠0:=by
  rw [rank_one_neutral_large_winding_actual_correction upper d nt ny B L (by omega) le_rfl D W hk,
    rank_one_endpoint_plus_correction_sum (by omega) nt ny hp,S,sum_singleton]
  have R:r∈rankOnePositiveEndpointCorrectionSupport k τ Y:=by rw [S];simp
  exact mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega)))
    ((rank_one_endpoint_plus_correction_support_nonzero (by omega) nt ny hp _ (mem_filter.mp R).1).mpr R)

#print axioms rank_one_endpoint_plus_correction_support_nonzero
#print axioms rank_one_endpoint_minus_correction_support_nonzero
#print axioms rank_one_neutral_large_winding_actual_correction
#print axioms rank_one_positive_endpoint_singleton_nonzero
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
