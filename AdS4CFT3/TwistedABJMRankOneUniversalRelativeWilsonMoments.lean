import AdS4CFT3.TwistedABJMRankOneActualMultitraceFibreSum
/-! # Exact universal abelian relative-Wilson coefficient selection

For a multitrace of total winding zero, its actual rank-one
insertion is r^b where b is total upper winding (not required
zero). At positive universal genus parameter p, g=2p+1,
the true regular index extends by zero at forbidden ratios
as k Σ_{r^k=τ⁻¹} r^b[−k⁴P(r)]^p. This uses physical
zero extension rather than adding singular nonzero weights.
Expanding the genuine doublet polynomials L^p,U^p yields
exact integer root moments at shifted winding j−i+b.
For k>2p+|b| only the zero shifted winding contributes.
In particular a center-neutral relative insertion with
2p<|b| and k>2p+|b| has exact zero complete signed index.
This is an actual finite-rank and finite-level selection
rule distinct from the all-rank center-charge rule. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
variable {k:ℕ}{τ:ℂ}{Y H:Flavors}

theorem rank_one_universal_odd_total_zero_multitrace_all_ratios {J:Type*}[Fintype J](upper:J→Bool)(d:J→ℤ)
    (hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)(D:∑i:J,d i=0)
    {p:ℕ}(hp:0<p):
    actualAllGenusInsertedIndex (N:=1) (2*p+1) (rankOneUniversalOddFlux p) (rank_one_universal_odd_flux_balanced p)
      ny B H (actualOrbitalMultiTrace (k:=k) (τ:=τ) upper d)=
      (k:ℂ)*∑r:↥(nthRootsFinset k τ⁻¹),r.val^(rankOneMultitraceUpperWinding upper d)*
        (-(k:ℂ)^4*rankOneUniversalLaurentMatter Y r.val)^p:=by
  rw [rank_one_complete_total_zero_multitrace_fibre_sum upper d hk nt ny B D]
  have E(r:↥(rankOneRegularRatioFinset k τ Y)):
      rankOneRatioOrbitalWeight (2*p+1) (rankOneUniversalOddFlux p) k H r.val=
        (-(k:ℂ)^4*rankOneUniversalLaurentMatter Y r.val)^p:=by
    have C:=((rank_one_regular_ratio_mem_iff hk nt Y r.val).mp r.property).2
    have nr:r.val≠0:=by intro E;rw [E,zero_pow hk.ne',mul_zero] at C;exact zero_ne_one C
    exact rank_one_universal_odd_weight_laurent L nr p
  simp_rw [E]
  congr 1
  let S:=nthRootsFinset k τ⁻¹
  let f(r:ℂ):ℂ:=r^(rankOneMultitraceUpperWinding upper d)*(-(k:ℂ)^4*rankOneUniversalLaurentMatter Y r)^p
  have S0:rankOneRegularRatioFinset k τ Y=S.filter (regular Y):=rfl
  change (∑r:↥(rankOneRegularRatioFinset k τ Y),f r.val)=∑r:↥S,f r.val
  rw [S0,Finset.sum_coe_sort (S.filter (regular Y)) f,Finset.sum_coe_sort S f,Finset.sum_filter]
  apply sum_congr rfl
  intro r R
  by_cases reg:regular Y r
  · simp [reg]
  · have nr:r≠0:=by
      intro F
      have E:r^k=τ⁻¹:=(mem_nthRootsFinset hk _).mp R
      rw [F,zero_pow hk.ne'] at E
      exact (inv_ne_zero nt) E.symm
    simp [reg,f,rank_one_universal_laurent_matter_vanishes ny nr reg,zero_pow hp.ne']

theorem rank_one_relative_wilson_laurent_power_expansion(Y:Flavors){r:ℂ}(nr:r≠0)(p:ℕ)(w:ℤ):
    r^w*(rankOneUniversalLaurentMatter Y r)^p=
      ∑a∈range (2*p+1),∑b∈range (2*p+1),
        (rankOneLowerMatterPolynomial Y^p).coeff a*(rankOneUpperMatterPolynomial Y^p).coeff b*
        r^((b:ℤ)-(a:ℤ)+w):=by
  rw [rank_one_universal_laurent_power_expansion Y nr p,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  rw [zpow_add₀ nr]
  ring

theorem rank_one_relative_wilson_odd_genus_double_moment_formula {J:Type*}[Fintype J](upper:J→Bool)(d:J→ℤ)
    (hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)(D:∑i:J,d i=0)
    {p:ℕ}(hp:0<p):
    actualAllGenusInsertedIndex (N:=1) (2*p+1) (rankOneUniversalOddFlux p) (rank_one_universal_odd_flux_balanced p)
      ny B H (actualOrbitalMultiTrace (k:=k) (τ:=τ) upper d)=
      (k:ℂ)*(-(k:ℂ)^4)^p*
        (∑a∈range (2*p+1),∑b∈range (2*p+1),
          (rankOneLowerMatterPolynomial Y^p).coeff a*(rankOneUpperMatterPolynomial Y^p).coeff b*
          rankOneFullRatioMoment k τ ((b:ℤ)-(a:ℤ)+rankOneMultitraceUpperWinding upper d)):=by
  rw [rank_one_universal_odd_total_zero_multitrace_all_ratios upper d hk nt ny B L D hp]
  let w:=rankOneMultitraceUpperWinding upper d
  have E(r:↥(nthRootsFinset k τ⁻¹)):
      r.val^w*(-(k:ℂ)^4*rankOneUniversalLaurentMatter Y r.val)^p=
      (-(k:ℂ)^4)^p*(r.val^w*(rankOneUniversalLaurentMatter Y r.val)^p):=by rw [mul_pow];ring
  change (k:ℂ)*(∑r:↥(nthRootsFinset k τ⁻¹),r.val^w*(-(k:ℂ)^4*rankOneUniversalLaurentMatter Y r.val)^p)=_
  simp_rw [E]
  rw [←mul_sum,←mul_assoc]
  congr 1
  have R(r:↥(nthRootsFinset k τ⁻¹)):r.val≠0:=by
    intro E
    have T:r.val^k=τ⁻¹:=(mem_nthRootsFinset hk _).mp r.property
    rw [E,zero_pow hk.ne'] at T
    exact (inv_ne_zero nt) T.symm
  simp_rw [fun r:↥(nthRootsFinset k τ⁻¹)=>rank_one_relative_wilson_laurent_power_expansion Y (R r) p w]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro b _
  rw [←mul_sum]
  rfl

theorem rank_one_relative_wilson_shifted_moment_high_level
    {p:ℕ}{w:ℤ}(hk:2*p+w.natAbs<k)(nt:τ≠0){a b:ℕ}(ha:a∈range (2*p+1))(hb:b∈range (2*p+1)):
    rankOneFullRatioMoment k τ ((b:ℤ)-(a:ℤ)+w)=if (b:ℤ)-(a:ℤ)+w=0 then (k:ℂ) else 0:=by
  have kp:0<k:=by omega
  split_ifs with E
  · rw [E,rank_one_full_ratio_moment_zero kp nt]
  · apply rank_one_full_ratio_moment_vanishes kp
    intro H
    have L:=Int.natAbs_le_of_dvd_ne_zero H E
    rw [Int.natAbs_natCast] at L
    have ha':a<2*p+1:=mem_range.mp ha
    have hb':b<2*p+1:=mem_range.mp hb
    omega

theorem rank_one_relative_wilson_high_level_exact {J:Type*}[Fintype J](upper:J→Bool)(d:J→ℤ)
    (nt:τ≠0)(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)(D:∑i:J,d i=0)
    {p:ℕ}(hp:0<p)(hk:2*p+(rankOneMultitraceUpperWinding upper d).natAbs<k):
    actualAllGenusInsertedIndex (N:=1) (2*p+1) (rankOneUniversalOddFlux p) (rank_one_universal_odd_flux_balanced p)
      ny B H (actualOrbitalMultiTrace (k:=k) (τ:=τ) upper d)=
      (k:ℂ)^2*(-(k:ℂ)^4)^p*
      (∑a∈range (2*p+1),∑b∈range (2*p+1),if (b:ℤ)-(a:ℤ)+rankOneMultitraceUpperWinding upper d=0 then
        (rankOneLowerMatterPolynomial Y^p).coeff a*(rankOneUpperMatterPolynomial Y^p).coeff b else 0):=by
  rw [rank_one_relative_wilson_odd_genus_double_moment_formula upper d (by omega) nt ny B L D hp]
  let w:=rankOneMultitraceUpperWinding upper d
  have E(a:ℕ)(ha:a∈range (2*p+1)):
      (∑b∈range (2*p+1),(rankOneLowerMatterPolynomial Y^p).coeff a*(rankOneUpperMatterPolynomial Y^p).coeff b*
        rankOneFullRatioMoment k τ ((b:ℤ)-(a:ℤ)+w))=
      (∑b∈range (2*p+1),if (b:ℤ)-(a:ℤ)+w=0 then
        (rankOneLowerMatterPolynomial Y^p).coeff a*(rankOneUpperMatterPolynomial Y^p).coeff b else 0)*(k:ℂ):=by
    rw [sum_mul]
    apply sum_congr rfl
    intro b hb
    rw [rank_one_relative_wilson_shifted_moment_high_level hk nt ha hb]
    split_ifs <;>simp
  have S:(∑a∈range (2*p+1),∑b∈range (2*p+1),(rankOneLowerMatterPolynomial Y^p).coeff a*(rankOneUpperMatterPolynomial Y^p).coeff b*
        rankOneFullRatioMoment k τ ((b:ℤ)-(a:ℤ)+w))=
      (∑a∈range (2*p+1),∑b∈range (2*p+1),if (b:ℤ)-(a:ℤ)+w=0 then
        (rankOneLowerMatterPolynomial Y^p).coeff a*(rankOneUpperMatterPolynomial Y^p).coeff b else 0)*(k:ℂ):=by
    rw [sum_mul]
    exact sum_congr rfl E
  rw [S]
  ring

theorem rank_one_relative_wilson_high_level_large_winding_zero {J:Type*}[Fintype J](upper:J→Bool)(d:J→ℤ)
    (nt:τ≠0)(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)(D:∑i:J,d i=0)
    {p:ℕ}(hp:0<p)(W:2*p<(rankOneMultitraceUpperWinding upper d).natAbs)
    (hk:2*p+(rankOneMultitraceUpperWinding upper d).natAbs<k):
    actualAllGenusInsertedIndex (N:=1) (2*p+1) (rankOneUniversalOddFlux p) (rank_one_universal_odd_flux_balanced p)
      ny B H (actualOrbitalMultiTrace (k:=k) (τ:=τ) upper d)=0:=by
  rw [rank_one_relative_wilson_high_level_exact upper d nt ny B L D hp hk]
  have E(a:ℕ)(ha:a∈range (2*p+1)):
      (∑b∈range (2*p+1),if (b:ℤ)-(a:ℤ)+rankOneMultitraceUpperWinding upper d=0 then
        (rankOneLowerMatterPolynomial Y^p).coeff a*(rankOneUpperMatterPolynomial Y^p).coeff b else 0)=0:=by
    apply sum_eq_zero
    intro b hb
    have N:(b:ℤ)-(a:ℤ)+rankOneMultitraceUpperWinding upper d≠0:=by
      intro E
      have ha':a<2*p+1:=mem_range.mp ha
      have hb':b<2*p+1:=mem_range.mp hb
      omega
    simp [N]
  rw [sum_eq_zero E,mul_zero]

#print axioms rank_one_universal_odd_total_zero_multitrace_all_ratios
#print axioms rank_one_relative_wilson_high_level_exact
#print axioms rank_one_relative_wilson_high_level_large_winding_zero
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
