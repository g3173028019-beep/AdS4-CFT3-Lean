import AdS4CFT3.TwistedABJMActualDeterminantCenterReducedSector
import AdS4CFT3.TwistedABJMActualRelativeDeterminantSectorLocalCard
/-! # Exact physical determinant populations and center-order divisibility

Count actual regular active Weyl vacua in each normalized
relative determinant sector. Each center block contributes
its exact orbit multiplicity to its own label, and the sum
of counts over all kth roots equals the entire physical
active count. The sector population is divisible by the
order of the label (each contributing center block is),
and at coprime rank/level it is divisible by k even for
the trivial charge. This is finite counting, not a claim
of uniform occupation or phase alignment. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ a:ℂ}{Y:Flavors}

theorem actual_det_sector_card_indicator(ny:∀b,Y b≠0)(B:balanced Y)(ρ:ℂ):
    let X:=Quotient (activeWeylSetoid N k τ Y)
    letI:Finite X:=finite_original_active_Weyl_spectrum N k τ ny B
    letI:Fintype X:=Fintype.ofFinite _
    Nat.card (ActualRelativeDeterminantSector N k τ Y a ρ)=
      ∑o:X,if actualNormalizedRelativeDet a o=ρ then (1:ℕ) else 0:=by
  let X:=Quotient (activeWeylSetoid N k τ Y)
  letI:Finite X:=finite_original_active_Weyl_spectrum N k τ ny B
  letI:Fintype X:=Fintype.ofFinite _
  letI:Fintype (ActualRelativeDeterminantSector N k τ Y a ρ):=Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  change Fintype.card {o:X//actualNormalizedRelativeDet a o=ρ}=_
  rw [Fintype.card_subtype,sum_boole]
  rfl

theorem actual_det_sector_card_center_weighted(ny:∀b,Y b≠0)(B:balanced Y)(ρ:ℂ):
    let Q:=ActualCenterReducedSpectrum N k τ Y
    letI:Finite (Quotient (activeWeylSetoid N k τ Y)):=finite_original_active_Weyl_spectrum N k τ ny B
    letI:Fintype Q:=Fintype.ofFinite _
    Nat.card (ActualRelativeDeterminantSector N k τ Y a ρ)=
      ∑q:Q,if actualCenterReducedDeterminantLabel a q=ρ then actualCenterReducedMultiplicity q else 0:=by
  let G:=rootsOfUnity k ℂ
  let X:=Quotient (activeWeylSetoid N k τ Y)
  let Q:=ActualCenterReducedSpectrum N k τ Y
  letI:Finite X:=finite_original_active_Weyl_spectrum N k τ ny B
  letI:Fintype X:=Fintype.ofFinite _
  letI:Fintype Q:=Fintype.ofFinite _
  letI (q:Q):Fintype (MulAction.orbit G q.out):=Fintype.ofFinite _
  let f:X→ℕ:=fun o=>if actualNormalizedRelativeDet a o=ρ then 1 else 0
  let e:=MulAction.selfEquivSigmaOrbits G X
  rw [actual_det_sector_card_indicator ny B ρ]
  change (∑o:X,f o)=∑q:Q,if actualCenterReducedDeterminantLabel a q=ρ then actualCenterReducedMultiplicity q else 0
  calc
    _=(∑p:Σ q:Q,MulAction.orbit G q.out,f p.2.val):=(Equiv.sum_comp e.symm f).symm
    _=∑q:Q,∑p:MulAction.orbit G q.out,f p.val:=Fintype.sum_sigma _
    _=_:=by
      apply sum_congr rfl
      intro q _
      have E(p:MulAction.orbit G q.out):f p.val=f q.out:=by
        obtain ⟨b,B⟩:=p.property
        unfold f actualNormalizedRelativeDet
        rw [←B,actual_orbital_relative_det_center]
      rw [sum_congr rfl (fun p _=>E p),sum_const]
      have Q':(Quotient.mk _ q.out:Q)=q:=Quotient.out_eq' _
      have M:actualCenterReducedMultiplicity q=Nat.card (MulAction.orbit G q.out):=
        (congrArg actualCenterReducedMultiplicity Q').symm
      rw [M,Nat.card_eq_fintype_card]
      unfold f
      rw [←actual_center_reduced_det_label_out]
      split_ifs <;>simp

theorem actual_det_order_divides_sector_card(hk:0<k)(A:a^k=τ)
    (ny:∀b,Y b≠0)(B:balanced Y)(ρ:ℂ):
    orderOf ρ∣Nat.card (ActualRelativeDeterminantSector N k τ Y a ρ):=by
  letI:Finite (Quotient (activeWeylSetoid N k τ Y)):=finite_original_active_Weyl_spectrum N k τ ny B
  let Q:=ActualCenterReducedSpectrum N k τ Y
  letI:Fintype Q:=Fintype.ofFinite _
  rw [actual_det_sector_card_center_weighted ny B ρ]
  apply dvd_sum
  intro q _
  by_cases E:actualCenterReducedDeterminantLabel a q=ρ
  · rw [if_pos E]
    have F:actualNormalizedRelativeDet a q.out=ρ:=(actual_center_reduced_det_label_out a q).symm.trans E
    have Q':(Quotient.mk _ q.out:Q)=q:=Quotient.out_eq' _
    have M:actualCenterReducedMultiplicity q=Nat.card (MulAction.orbit (rootsOfUnity k ℂ) q.out):=
      (congrArg actualCenterReducedMultiplicity Q').symm
    rw [M,←F]
    exact actual_det_order_divides_center_block_multiplicity hk A q.out
  · rw [if_neg E]
    exact dvd_zero _

theorem actual_det_sector_card_dvd_by_k_at_coprime(hk:0<k)(Cop:Nat.Coprime N k)
    (ny:∀b,Y b≠0)(B:balanced Y)(ρ:ℂ):
    k∣Nat.card (ActualRelativeDeterminantSector N k τ Y a ρ):=by
  letI:Finite (Quotient (activeWeylSetoid N k τ Y)):=finite_original_active_Weyl_spectrum N k τ ny B
  let Q:=ActualCenterReducedSpectrum N k τ Y
  letI:Fintype Q:=Fintype.ofFinite _
  rw [actual_det_sector_card_center_weighted ny B ρ]
  apply dvd_sum
  intro q _
  by_cases E:actualCenterReducedDeterminantLabel a q=ρ
  · rw [if_pos E]
    have Q':(Quotient.mk _ q.out:Q)=q:=Quotient.out_eq' _
    rw [←Q']
    change k∣Nat.card (MulAction.orbit (rootsOfUnity k ℂ) q.out)
    rw [actual_center_coprime_block_count hk Cop]
  · rw [if_neg E]
    exact dvd_zero _

theorem actual_det_sector_card_partition(hk:0<k)(A:a^k=τ)
    (ny:∀b,Y b≠0)(B:balanced Y):
    letI:NeZero k:=⟨hk.ne'⟩
    letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
    (∑ρ:rootsOfUnity k ℂ,Nat.card (ActualRelativeDeterminantSector N k τ Y a ρ.val))=
      actualActiveOrbitCard N k τ Y:=by
  letI:NeZero k:=⟨hk.ne'⟩
  letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
  let X:=Quotient (activeWeylSetoid N k τ Y)
  letI:Finite X:=finite_original_active_Weyl_spectrum N k τ ny B
  letI:Fintype X:=Fintype.ofFinite _
  let D:X→ℂ:=actualNormalizedRelativeDet a
  simp_rw [actual_det_sector_card_indicator ny B]
  rw [sum_comm]
  unfold actualActiveOrbitCard
  rw [Nat.card_eq_fintype_card]
  calc
    _=∑_o:X,(1:ℕ):=by
      apply sum_congr rfl
      intro o _
      let q:=actualNormalizedRelativeLabel hk A o
      calc
        _=(if D o=(q.val:ℂ) then (1:ℕ) else 0):=by
          apply sum_eq_single q
          · intro ρ _ NE
            have R:D o≠(ρ.val:ℂ):=fun E=>NE ((actual_normalized_relative_label_eq_iff hk A o ρ).mp E).symm
            rw [if_neg R]
          · intro E
            exact False.elim (E (mem_univ _))
        _=_:=by rw [show (q.val:ℂ)=D o from actual_normalized_relative_label_val hk A o,if_pos rfl]
    _=_:=by simp [X]

#print axioms actual_det_sector_card_center_weighted
#print axioms actual_det_order_divides_sector_card
#print axioms actual_det_sector_card_partition
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
