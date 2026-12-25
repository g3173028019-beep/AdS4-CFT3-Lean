import AdS4CFT3.TwistedABJMRankOneActualJointIndexResponse
/-! # Exact rank-one support deficit at all four actual chiral poles

The only forbidden relative ratios at rank one are the four
physical matter singular values Y₀,Y₁,Y₂⁻¹,Y₃⁻¹, with
duplicates removed. A forbidden ratio lies on the actual
ratio spectrum precisely if τ r^k=1. The complete genuine
active original spectrum consequently has exactly
   k (k − card {forbidden ratios with τ r^k=1})
roots. This treats coincident flavor poles correctly instead
of subtracting four algebraically duplicated roots.

In particular if none of these four τ r^k resonance tests
holds, saturation k² follows for arbitrary nonzero balanced
Y and τ, not only integer-independent principal angles of
finite-order τ. The previously checked genuine joint source
response then applies without additional local enumeration
assumptions throughout this explicit physical nonresonant
rank-one region. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
variable {Y H:Flavors}{τ:ℂ}{k:ℕ}

def rankOneForbiddenRatios(Y:Flavors):Finset ℂ:={Y 0,Y 1,(Y 2)⁻¹,(Y 3)⁻¹}

def rankOneForbiddenActiveRatioCandidates(k:ℕ)(τ:ℂ)(Y:Flavors):Finset ℂ:=
  (rankOneForbiddenRatios Y).filter (fun r=>τ*r^k=1)

theorem rank_one_regular_iff_not_forbidden {Y:Flavors}(ny:∀a,Y a≠0)(r:ℂ):
    regular Y r↔r∉rankOneForbiddenRatios Y:=by
  have A:1-Y 2*r≠0↔r≠(Y 2)⁻¹:=by
    constructor
    · intro H E;apply H;rw [E,mul_inv_cancel₀ (ny 2),sub_self]
    · intro H E;apply H
      have F:Y 2*r=1:=(sub_eq_zero.mp E).symm
      calc
        r=(Y 2)⁻¹*(Y 2*r):=by rw [←mul_assoc,inv_mul_cancel₀ (ny 2),one_mul]
        _=_:=by rw [F,mul_one]
  have B:1-Y 3*r≠0↔r≠(Y 3)⁻¹:=by
    constructor
    · intro H E;apply H;rw [E,mul_inv_cancel₀ (ny 3),sub_self]
    · intro H E;apply H
      have F:Y 3*r=1:=(sub_eq_zero.mp E).symm
      calc
        r=(Y 3)⁻¹*(Y 3*r):=by rw [←mul_assoc,inv_mul_cancel₀ (ny 3),one_mul]
        _=_:=by rw [F,mul_one]
  unfold regular numerator denominator rankOneForbiddenRatios
  simp only [mul_ne_zero_iff,A,B,sub_ne_zero,Finset.mem_insert,Finset.mem_singleton,not_or]
  tauto

theorem rank_one_forbidden_candidate_intersection(hk:0<k)(nt:τ≠0):
    rankOneForbiddenActiveRatioCandidates k τ Y=(nthRootsFinset k τ⁻¹)∩rankOneForbiddenRatios Y:=by
  ext r
  rw [rankOneForbiddenActiveRatioCandidates,mem_filter,mem_inter,mem_nthRootsFinset hk]
  constructor
  · rintro ⟨R,C⟩
    refine ⟨?_,R⟩
    calc
      r^k=τ⁻¹*(τ*r^k):=by rw [←mul_assoc,inv_mul_cancel₀ nt,one_mul]
      _=τ⁻¹:=by rw [C,mul_one]
  · rintro ⟨C,R⟩
    exact ⟨R,by rw [C,mul_inv_cancel₀ nt]⟩

theorem rank_one_regular_ratio_finset_sdiff(ny:∀a,Y a≠0):
    rankOneRegularRatioFinset k τ Y=(nthRootsFinset k τ⁻¹)\rankOneForbiddenRatios Y:=by
  ext r
  rw [rankOneRegularRatioFinset,mem_filter,mem_sdiff,rank_one_regular_iff_not_forbidden ny]

theorem rank_one_exact_regular_ratio_count(hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0):
    (rankOneRegularRatioFinset k τ Y).card=
      k-(rankOneForbiddenActiveRatioCandidates k τ Y).card:=by
  rw [rank_one_regular_ratio_finset_sdiff ny,rank_one_forbidden_candidate_intersection hk nt]
  let A:=nthRootsFinset k τ⁻¹
  let B:=rankOneForbiddenRatios Y
  have E:(A\B).card+(A∩B).card=A.card:=Finset.card_sdiff_add_card_inter _ _
  have C:A.card=k:=by
    unfold A
    have w:=Complex.isPrimitiveRoot_exp k hk.ne'
    rw [nthRootsFinset_def,Multiset.toFinset_card_of_nodup (w.nthRoots_nodup (inv_ne_zero nt)),
      w.card_nthRoots,if_pos (IsAlgClosed.exists_pow_nat_eq _ hk)]
  change (A\B).card=k-(A∩B).card
  omega

theorem rank_one_exact_original_support_count(hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0)(B:balanced Y):
    Nat.card (Quotient (activeWeylSetoid 1 k τ Y))=
      (k-(rankOneForbiddenActiveRatioCandidates k τ Y).card)*k:=by
  rw [Nat.card_congr (actualActiveWeylQuotientEquiv ny B),rank_one_active_card_eq_ratio_times_level hk nt ny B,
    rank_one_exact_regular_ratio_count hk nt ny]

theorem rank_one_resonance_candidates_empty {Y:Flavors}{τ:ℂ}{k:ℕ}
    (H0:τ*(Y 0)^k≠1)(H1:τ*(Y 1)^k≠1)
    (H2:τ*((Y 2)⁻¹)^k≠1)(H3:τ*((Y 3)⁻¹)^k≠1):
    rankOneForbiddenActiveRatioCandidates k τ Y=∅:=by
  ext r
  rw [rankOneForbiddenActiveRatioCandidates,mem_filter]
  simp only [rankOneForbiddenRatios,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty,iff_false]
  rintro ⟨h,E⟩
  rcases h with h|h|h|h
  · exact H0 (h ▸ E)
  · exact H1 (h ▸ E)
  · exact H2 (h ▸ E)
  · exact H3 (h ▸ E)

theorem rank_one_actual_original_saturated_of_explicit_nonresonance (hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0)(B:balanced Y)
    (H0:τ*(Y 0)^k≠1)(H1:τ*(Y 1)^k≠1)
    (H2:τ*((Y 2)⁻¹)^k≠1)(H3:τ*((Y 3)⁻¹)^k≠1):
    Nat.card (ActiveOriginalPoint 1 k τ Y)=k^2:=by
  apply rank_one_active_original_saturated_count_of_quotient ny B
  rw [rank_one_active_card_eq_ratio_times_level hk nt ny B,rank_one_exact_regular_ratio_count hk nt ny,
    rank_one_resonance_candidates_empty H0 H1 H2 H3,card_empty,Nat.sub_zero,pow_two]

theorem rank_one_explicit_nonresonance_physical_full_joint_response
    (hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (H0:τ*(Y 0)^k≠1)(H1:τ*(Y 1)^k≠1)
    (H2:τ*((Y 2)⁻¹)^k≠1)(H3:τ*((Y 3)⁻¹)^k≠1)
    (h:Flavors)(HB:∑a:Fin 4,h a=0)(u:ℂ)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    let A:=ActiveOriginalPoint 1 k τ Y
    letI:Fintype A:=@Fintype.ofFinite _ (rankOneActiveOriginalFinite ny B)
    HasDerivAt (rankOnePhysicalJointSourceIndex g n Bn k τ ny B H h HB u)
      (∑a:A,rootRepresentativeWeight g n k τ Y H a.val*
        actualAllGenusOrbitalLogRate g n k Y H a.val (actualChemicalHolonomyDrift a.property h u) h) 0:=
  rank_one_saturated_full_physical_joint_source_response hk nt ny B L
    (rank_one_actual_original_saturated_of_explicit_nonresonance hk nt ny B H0 H1 H2 H3)
    h HB u g n Bn

#print axioms rank_one_exact_original_support_count
#print axioms rank_one_actual_original_saturated_of_explicit_nonresonance
#print axioms rank_one_explicit_nonresonance_physical_full_joint_response
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
