import AdS4CFT3.TwistedABJMReciprocalFullIndex
/-! # Closed full finite Bethe index at N=k on the reciprocal-pair torus
At maximal filling both nodes occupy *all* k roots, so the previously
derived complete center-fixed weight now equals the entire regular
index. The nontrivial character product collapses only here because
the four physical tangent slopes cancel pointwise. All k-dependent
Jacobian and vector factors cancel, leaving a single explicit quotient
quartet to the kth power, with the fixed genus-three lift sign. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Complex
variable {k:ℕ}[NeZero k]{ω:ℂ}

theorem powered_reciprocal (a b:ℂ):powered k (reciprocalFlavor a b)=reciprocalFlavor (a^k) (b^k):=by
  funext i;fin_cases i <;>simp [powered,reciprocalFlavor,inv_pow]

theorem paired_maximal_admissible {a b τ:ℂ}(na:a≠0)(nb:b≠0)(nt:τ≠0)(A:τ⁻¹≠a^k)(B:τ⁻¹≠b^k):
    admissibleUnit τ (powered k (reciprocalFlavor a b)):=by
  have p:=pow_ne_zero k na;have q:=pow_ne_zero k nb
  have reg:regular (reciprocalFlavor (a^k) (b^k)) τ⁻¹:=(reciprocal_regular_iff _ _ p q _).mpr ⟨A,B⟩
  rw [powered_reciprocal];exact ⟨nt,by rw [no_force_reciprocal _ _ p q reg];exact one_ne_zero,reg⟩

def forgetMaximalSector {N l:ℕ}{τ:ℂ}{Y:Flavors}(Q:EqualFixed N ω l τ Y):EqualReduced N l τ Y:=
  ⟨⟨Q.val.val,Q.val.property.1,Q.val.property.2.2.1,Q.val.property.2.2.2⟩,Q.property⟩

theorem fully_occupied_spectra (w:IsPrimitiveRoot ω k)(hk:0<k){a b τ:ℂ}
    (na:a≠0)(nb:b≠0)(nt:τ≠0)(A:τ⁻¹≠a^k)(B:τ⁻¹≠b^k)
    (P:EqualReduced k k τ (reciprocalFlavor a b)):
    P.val.val=(phaseCircle ω k hk 1,phaseCircle ω k hk τ⁻¹):=by
  let e:=occupationEquiv w hk k na nb nt A B
  have yes:(e P).val∈twoRootLists ω k hk k τ:=(e P).property
  change P.val.val∈twoRootLists ω k hk k τ at yes
  simp only [twoRootLists,mem_product,mem_powersetCard] at yes
  exact Prod.ext (eq_of_subset_of_card_le yes.1.1 (by rw [phase_circle_size w hk one_ne_zero,yes.1.2]))
    (eq_of_subset_of_card_le yes.2.1 (by rw [phase_circle_size w hk (inv_ne_zero nt),yes.2.2]))

theorem maximal_filling_uses_any_actual_orbit (w:IsPrimitiveRoot ω k)(hk:0<k){a b τ:ℂ}
    (na:a≠0)(nb:b≠0)(nt:τ≠0)(A:τ⁻¹≠a^k)(B:τ⁻¹≠b^k)(P:EqualReduced k k τ (reciprocalFlavor a b)):
    fullPairedSum w hk k na nb nt A B=labelledOccupation P:=by
  let e:=occupationEquiv w hk k na nb nt A B
  let L:=twoRootLists ω k hk k τ
  have only(q:L):q=e P:=by
    have S:e.symm q=P:=Subtype.ext (Subtype.ext
      ((fully_occupied_spectra w hk na nb nt A B (e.symm q)).trans (fully_occupied_spectra w hk na nb nt A B P).symm))
    exact (e.apply_symm_apply q).symm.trans (congrArg e S)
  have all:(univ:Finset ↥L)={e P}:=by ext q;simp only [mem_univ,mem_singleton,true_iff];exact only q
  change (∑q:↥L,labelledOccupation (e.symm q))=labelledOccupation P
  rw [all,sum_singleton,e.symm_apply_apply]

theorem filled_charged_determinants_clear (w:IsPrimitiveRoot ω k)(hk:0<k){a b τ:ℂ}
    (na:a≠0)(nb:b≠0)(nt:τ≠0)(A:τ⁻¹≠a^k)(B:τ⁻¹≠b^k)(r:ℂ)(lock:r^k=τ⁻¹):
    closedSingleCover k ω (reciprocalFlavor a b) r=
      (-1:ℂ)^(k^2)*(relativeMatter (reciprocalFlavor (a^k) (b^k)) τ⁻¹)^k:=by
  let Y:=reciprocalFlavor a b
  have reg:regular (powered k Y) (r^k):=by rw [lock];exact (paired_maximal_admissible na nb nt A B).2.2
  have zero(t:Fin k):abelianSheetSlope ω Y r t=0:=no_tangent_force_reciprocal a b na nb
    ((no_hidden_sheet_poles w hk Y r).mpr reg t)
  have D(s:Fin k):pairMode (k:ℂ) ω (abelianSheetSlope ω Y r) s=(k:ℂ)^2:=by
    simp [pairMode,orbitMean,upperFrequency,lowerFrequency,zero]
  have scale:(k:ℂ)^2*((k:ℂ)^2)^(k-1)=(k:ℂ)^(2*k):=by rw [←pow_succ',←pow_mul,Nat.sub_add_cancel hk]
  have nk:(k:ℂ)≠0:=by exact_mod_cast hk.ne'
  change closedSingleCover k ω Y r=_
  rw [closedSingleCover]
  simp only [D,prod_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,scale,lock,Nat.one_mul,Y,
    powered_reciprocal]
  field_simp [nk] <;>ring

theorem full_reciprocal_rank_equals_level_closed (w:IsPrimitiveRoot ω k)(hk:0<k){a b τ:ℂ}
    (na:a≠0)(nb:b≠0)(nt:τ≠0)(A:τ⁻¹≠a^k)(B:τ⁻¹≠b^k):
    fullPairedSum w hk k na nb nt A B=
      (-1:ℂ)^(k^2)*(relativeMatter (reciprocalFlavor (a^k) (b^k)) τ⁻¹)^k:=by
  let Y:=reciprocalFlavor a b
  let adm:admissibleUnit τ (powered k Y):=paired_maximal_admissible na nb nt A B
  let low:=actualOneVacuum τ (powered k Y) adm
  let e:=equal_rank_vacuum_equivalence w hk 1 1 τ Y
  let high:=e.symm low
  let r:=chosenFixedRatio k hk τ Y adm
  have yn(i):Y i≠0:=by fin_cases i <;>simp [Y,reciprocalFlavor,na,nb]
  have C:genuineFixedWeight high=closedSingleCover k ω Y r:=by
    have E:=whole_regular_maximal_fixed_index w hk τ Y yn adm
    simpa only [maximalCenterList,dif_pos adm,sum_singleton,r,chosenFixedRatio,high,e,low] using E
  have G:∃P:EqualReduced (1*k) (k*1) τ (reciprocalFlavor a b),labelledOccupation P=closedSingleCover k ω Y r:=
    ⟨forgetMaximalSector high,C⟩
  have G':∃P:EqualReduced k k τ (reciprocalFlavor a b),labelledOccupation P=closedSingleCover k ω Y r:=by
    let F(n l:ℕ):Prop:=∃P:EqualReduced n l τ (reciprocalFlavor a b),labelledOccupation P=closedSingleCover k ω Y r
    exact (congrArg₂ F (Nat.one_mul k) (Nat.mul_one k)).mp G
  obtain ⟨P,H⟩:=G'
  exact (maximal_filling_uses_any_actual_orbit w hk na nb nt A B P).trans
    (H.trans (filled_charged_determinants_clear w hk na nb nt A B r (chosen_ratio_power hk τ Y adm)))

#print axioms filled_charged_determinants_clear
#print axioms full_reciprocal_rank_equals_level_closed
end AdS4CFT3.Twisted.CyclicSector
