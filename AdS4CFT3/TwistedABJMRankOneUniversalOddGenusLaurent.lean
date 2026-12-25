import AdS4CFT3.TwistedABJMRankOneUniversalRootMoments
/-! # All positive odd universal genera at rank one: exact Laurent extension

Write g=2p+1 with p>0 and n_a=−p. This is the actual
integer-balanced universal twist. For each genuine abelian
ratio, its physical orbital weight equals the pth power
of the original genus-three weight:
  W_{2p+1}(r)=[−k⁴ P(r)]^p.
At a forbidden material ratio P=0, this extension still
vanishes for p>0. Thus the complete original signed index is
exactly k Σ_{r^k=τ⁻¹}[−k⁴ P(r)]^p even when chiral roots
are excluded by physical regularity. Genus one p=0 is
intentionally excluded from this extension: its true count
would otherwise incorrectly include forbidden roots. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
variable {k:ℕ}{τ:ℂ}{Y H:Flavors}

def rankOneUniversalOddFlux(p:ℕ):Fin 4→ℤ:=fun _=>-(p:ℤ)

theorem rank_one_universal_odd_flux_balanced(p:ℕ):
    ∑a:Fin 4,rankOneUniversalOddFlux p a=2*(1-((2*p+1:ℕ):ℤ)):=by
  simp only [rankOneUniversalOddFlux,Fin.sum_univ_four,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  ring

theorem rank_one_universal_odd_weight_power(p:ℕ)(H:Flavors)(r:ℂ):
    rankOneRatioOrbitalWeight (2*p+1) (rankOneUniversalOddFlux p) k H r=
      (rankOneRatioOrbitalWeight 3 universalThreePhysicalFlux k H r)^p:=by
  let M(a:Fin 4):ℂ:=liftedRamond H 1 (rankOneRatioSquareRoot r) a
  change ((k:ℂ)^2)^(((2*p+1:ℕ):ℤ)-1)*(∏a:Fin 4,(M a)^(1-((2*p+1:ℕ):ℤ)-(-(p:ℤ))))=
    (((k:ℂ)^2)^(2:ℤ)*(∏a:Fin 4,(M a)^(-1:ℤ)))^p
  have E:((2*p+1:ℕ):ℤ)-1=2*(p:ℤ):=by push_cast;ring
  have F:1-((2*p+1:ℕ):ℤ)-(-(p:ℤ))=(-1:ℤ)*(p:ℤ):=by push_cast;ring
  rw [E,F,zpow_mul,zpow_natCast,mul_pow,←Finset.prod_pow]
  simp_rw [zpow_mul,zpow_natCast]

theorem rank_one_universal_odd_weight_laurent(L:PhysicalHalfLift Y H){r:ℂ}(nr:r≠0)(p:ℕ):
    rankOneRatioOrbitalWeight (2*p+1) (rankOneUniversalOddFlux p) k H r=
      (-(k:ℂ)^4*rankOneUniversalLaurentMatter Y r)^p:=by
  rw [rank_one_universal_odd_weight_power,rank_one_universal_laurent_weight_exact L nr]

theorem rank_one_universal_odd_full_index_all_ratios(hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0)(B:balanced Y)
    (L:PhysicalHalfLift Y H){p:ℕ}(hp:0<p):
    originalActiveAllGenusIndex (2*p+1) (rankOneUniversalOddFlux p) (rank_one_universal_odd_flux_balanced p) 1 k τ ny B H=
      (k:ℂ)*∑r:↥(nthRootsFinset k τ⁻¹),(-(k:ℂ)^4*rankOneUniversalLaurentMatter Y r.val)^p:=by
  rw [rank_one_complete_original_index_ratio_sum hk nt ny B]
  have E(r:↥(rankOneRegularRatioFinset k τ Y)):
      rankOneRatioOrbitalWeight (2*p+1) (rankOneUniversalOddFlux p) k H r.val=
        (-(k:ℂ)^4*rankOneUniversalLaurentMatter Y r.val)^p:=by
    have C:=((rank_one_regular_ratio_mem_iff hk nt Y r.val).mp r.property).2
    have nr:r.val≠0:=by intro E;rw [E,zero_pow hk.ne',mul_zero] at C;exact zero_ne_one C
    exact rank_one_universal_odd_weight_laurent L nr p
  simp_rw [E]
  congr 1
  let S:=nthRootsFinset k τ⁻¹
  let f(r:ℂ):ℂ:=(-(k:ℂ)^4*rankOneUniversalLaurentMatter Y r)^p
  have S0:rankOneRegularRatioFinset k τ Y=S.filter (regular Y):=rfl
  change (∑r:↥(rankOneRegularRatioFinset k τ Y),f r.val)=∑r:↥S,f r.val
  rw [S0,Finset.sum_coe_sort (S.filter (regular Y)) f,Finset.sum_coe_sort S f,Finset.sum_filter]
  apply sum_congr rfl
  intro r R
  by_cases reg:regular Y r
  · simp [reg]
  · have nr:r≠0:=by
      intro E
      have T:r^k=τ⁻¹:=(mem_nthRootsFinset hk τ⁻¹).mp R
      rw [E,zero_pow hk.ne'] at T
      exact (inv_ne_zero nt) T.symm
    simp only [if_neg reg,f,rank_one_universal_laurent_matter_vanishes ny nr reg,mul_zero,zero_pow hp.ne']

#print axioms rank_one_universal_odd_weight_power
#print axioms rank_one_universal_odd_full_index_all_ratios
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
