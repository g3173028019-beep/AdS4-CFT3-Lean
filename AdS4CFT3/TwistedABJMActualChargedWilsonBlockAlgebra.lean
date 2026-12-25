import AdS4CFT3.TwistedABJMActualChargedWilsonBlockSupport
import AdS4CFT3.TwistedABJMActualNeutralWilsonPairing
/-! # Actual graded center-block Wilson multiplication and trace

Within a compatible genuine center block the charged basis values are
characters of the center. Their multiplication adds the winding charge;
different true center blocks have disjoint support. The actual
physical indexed trace of a charged block basis element is zero
unless its charge is neutral modulo k, and in the neutral case is the
actual block multiplicity times its original orbital weight. This
gives the complete blockwise graded multiplication and opposite-charge
pairing metric for the realized signed Wilson algebra, not a new
normalization of the physical residue.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}

theorem actual_center_charge_compatible_add(q r:ℤ)(o:ActualTraceOrbit N k τ Y)
    (Q:actualCenterChargeCompatible q o)(R:actualCenterChargeCompatible r o):
    actualCenterChargeCompatible (q+r) o:=by
  intro b S
  rw [zpow_add₀ (Units.ne_zero b.val),Q b S,R b S,mul_one]

theorem actual_charge_block_observable_multiply(q r:ℤ)(o p:ActualTraceOrbit N k τ Y)
    (Q:actualCenterChargeCompatible q o)(R:actualCenterChargeCompatible r o):
    actualChargeBlockObservable q o p*actualChargeBlockObservable r o p=
      actualChargeBlockObservable (q+r) o p:=by
  by_cases h:p∈MulAction.orbit (rootsOfUnity k ℂ) o
  · obtain ⟨b,E⟩:=h
    rw [actual_charge_block_observable_mem q o p Q b E,
      actual_charge_block_observable_mem r o p R b E,
      actual_charge_block_observable_mem (q+r) o p (actual_center_charge_compatible_add q r o Q R) b E,
      zpow_add₀ (Units.ne_zero b.val)]
  · simp [actualChargeBlockObservable,h]

theorem actual_charge_block_observable_distinct_multiply(q r:ℤ)
    (o o' p:ActualTraceOrbit N k τ Y)(D:actualCenterClass o≠actualCenterClass o'):
    actualChargeBlockObservable q o p*actualChargeBlockObservable r o' p=0:=by
  by_cases h:p∈MulAction.orbit (rootsOfUnity k ℂ) o
  · have h':p∉MulAction.orbit (rootsOfUnity k ℂ) o':=by
      intro F
      have E:actualCenterClass p=actualCenterClass o:=Quotient.sound h
      have E':actualCenterClass p=actualCenterClass o':=Quotient.sound F
      exact D (E.symm.trans E')
    rw [actualChargeBlockObservable,dif_neg h',mul_zero]
  · rw [actualChargeBlockObservable,dif_neg h,zero_mul]

theorem actual_charge_block_neutral_character_indicator(q:ℤ)
    (o p:ActualTraceOrbit N k τ Y)(D:(k:ℤ)∣q):
    actualChargeBlockObservable q o p=if actualCenterClass p=actualCenterClass o then 1 else 0:=by
  have C:actualCenterChargeCompatible q o:=by
    intro b _
    obtain ⟨m,E⟩:=D
    rw [E,zpow_mul,zpow_natCast,actual_center_root_phase,one_zpow]
  by_cases h:p∈MulAction.orbit (rootsOfUnity k ℂ) o
  · obtain ⟨b,E⟩:=h
    have F:actualCenterClass p=actualCenterClass o:=by
      rw [←E]
      exact actual_center_class_smul b o
    rw [actual_charge_block_observable_mem q o p C b E,if_pos F]
    obtain ⟨m,M⟩:=D
    rw [M,zpow_mul,zpow_natCast,actual_center_root_phase,one_zpow]
  · have F:actualCenterClass p≠actualCenterClass o:=fun E=>h (Quotient.exact E)
    rw [actualChargeBlockObservable,dif_neg h,if_neg F]

theorem actual_charge_block_observable_index(hk:0<k)(q:ℤ)
    (o:ActualTraceOrbit N k τ Y)(C:actualCenterChargeCompatible q o)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀b,Y b≠0)(B:balanced Y)(H:Flavors):
    actualAllGenusInsertedIndex g n Bn ny B H (actualChargeBlockObservable q o)=
      if (k:ℤ)∣q then actualCenterReducedWeightedWeight g n Bn ny B H (actualCenterClass o) else 0:=by
  by_cases D:(k:ℤ)∣q
  · rw [if_pos D]
    letI:Finite (ActualTraceOrbit N k τ Y):=finite_original_active_Weyl_spectrum N k τ ny B
    letI:Fintype (ActualCenterReducedSpectrum N k τ Y):=Fintype.ofFinite _
    have E:actualChargeBlockObservable q o=
        (fun p=> (fun r:ActualCenterReducedSpectrum N k τ Y=>if r=actualCenterClass o then 1 else 0)
          (actualCenterClass p)):=funext (fun p=>actual_charge_block_neutral_character_indicator q o p D)
    rw [E,actual_center_reduced_label_insertion_diagonal (N:=N) (k:=k) (τ:=τ)
      g n Bn ny B H (fun r=>if r=actualCenterClass o then 1 else 0),sum_eq_single (actualCenterClass o)]
    · simp
    · intro p _ ne
      simp [ne]
    · intro E
      exact False.elim (E (mem_univ _))
  · rw [if_neg D]
    exact actual_inserted_nontrivial_center_character_vanishes hk g n Bn ny B H _ _
      (actual_charge_block_observable_has_charge q o C) D

theorem actual_charge_block_pairing_metric(hk:0<k)(q r:ℤ)
    (o:ActualTraceOrbit N k τ Y)(Q:actualCenterChargeCompatible q o)(R:actualCenterChargeCompatible r o)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀b,Y b≠0)(B:balanced Y)(H:Flavors):
    actualAllGenusInsertedIndex g n Bn ny B H
      (fun p=>actualChargeBlockObservable q o p*actualChargeBlockObservable r o p)=
      if (k:ℤ)∣q+r then actualCenterReducedWeightedWeight g n Bn ny B H (actualCenterClass o) else 0:=by
  simp_rw [actual_charge_block_observable_multiply q r o _ Q R]
  exact actual_charge_block_observable_index hk (q+r) o (actual_center_charge_compatible_add q r o Q R)
    g n Bn ny B H

#print axioms actual_charge_block_observable_multiply
#print axioms actual_charge_block_pairing_metric
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
