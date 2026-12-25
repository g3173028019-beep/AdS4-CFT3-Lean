import AdS4CFT3.D4FluxActualCartanVectorSlotShiftData
import AdS4CFT3.D4FluxActualCartanOrdinaryClosedMultiplicity
import AdS4CFT3.D4FluxActualCartanTransverseLensHaarRank

/-! # Short exact positive-formula inputs for genuine transverse RS full-weight rank

Using the actual eight-slot product rank and the closed
ordinary formula, categorize the four shifts away from
zero, the large-magnitude shifts toward zero, and shifts
through ±1. Thus the true transverse coefficient count
is obtained from three explicitly weighted ordinary
multiplicity values minus the true cubic target's two
explicit values. This is a nonrecursive formula for the
actual signed transverse lens Haar rank, not a proposed
character-table extrapolation.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanTransverseClosedMultiplicity
open D4FluxActualCartanVectorSlotShiftData
  (awaySlot towardSlot reference away_slot_data toward_slot_large toward_slot_unit toward_slot_odd)
open D4FluxActualCartanSpinScalarComponents (allOdd)
open D4FluxActualCartanFockMismatchCount (baseDegree referenceChirality positivePattern)
open D4FluxActualCartanOrdinaryClosedMultiplicity (monoFromMinimum mono_minimum_exact matching_flip)
open D4FluxActualCartanMismatchHarmonicSum (harmonicFromMinimum exact_harmonic_minimum)
open D4FluxActualCartanMonogenicHaarRank (monoMultiplicity)
open D4FluxActualCartanVectorNullTangency (shiftedVector)
open D4FluxActualCartanTransverseTangencyRank (transverseCartanMultiplicity)
open D4FluxActualCartanTransverseLensHaarRank (transverseCartanHaar actual_signed_transverse_Cartan_Haar_rank)
open D4FluxActualScalarNullBidegreeCount (eo)
open D4FluxActualNullCoframeTransform (evenAxis oddAxis)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

def unitWeightCount (q:Fin 4→ℤ):ℕ:=
  ((Finset.univ:Finset (Fin 4)).filter (fun a=>(q a).natAbs=1)).card

theorem away_mono_count (q:Fin 4→ℤ) (Q:allOdd q) (n:ℕ) (b:Bool) (a:Fin 4):
    monoMultiplicity (shiftedVector q (awaySlot q a)) n b=
      monoFromMinimum n (baseDegree q+1) (decide (b=reference q)):=by
  have ⟨A,B,C⟩:=away_slot_data q Q a
  rw [mono_minimum_exact _ A,B]
  change monoFromMinimum n (baseDegree q+1) (decide (b=reference (shiftedVector q (awaySlot q a))))=_
  rw [C]

theorem toward_mono_count (q:Fin 4→ℤ) (Q:allOdd q) (n:ℕ) (b:Bool) (a:Fin 4):
    monoMultiplicity (shiftedVector q (towardSlot q a)) n b=
      if (q a).natAbs=1 then monoFromMinimum n (baseDegree q) (decide (b=(!reference q)))
      else monoFromMinimum n (baseDegree q-1) (decide (b=reference q)):=by
  have A:=toward_slot_odd q Q a
  rw [mono_minimum_exact _ A]
  change monoFromMinimum n (baseDegree (shiftedVector q (towardSlot q a)))
    (decide (b=reference (shiftedVector q (towardSlot q a))))=_
  by_cases H:(q a).natAbs=1
  · obtain ⟨B,C⟩:=toward_slot_unit q Q a H
    rw [if_pos H,B,C]
  · have E:0<(q a).natAbs:=by have W:=Q a;omega
    obtain ⟨B,C⟩:=toward_slot_large q Q a (by omega)
    rw [if_neg H,B,C]

theorem slot_pair_sum (q:Fin 4→ℤ) (F:Axis→ℕ):
    (∑i:Axis,F i)=∑a:Fin 4,(F (awaySlot q a)+F (towardSlot q a)):=by
  rw [←Equiv.sum_comp eo F,Fintype.sum_sum_type,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  change F (evenAxis a)+F (oddAxis a)=_
  by_cases P:0<q a <;>simp [awaySlot,towardSlot,P,add_comm]

def closedSourceMultiplicity (q:Fin 4→ℤ) (n:ℕ) (b:Bool):ℕ:=
  4*monoFromMinimum n (baseDegree q+1) (decide (b=reference q))+
    unitWeightCount q*monoFromMinimum n (baseDegree q) (decide (b=(!reference q)))+
    (4-unitWeightCount q)*monoFromMinimum n (baseDegree q-1) (decide (b=reference q))

theorem true_closed_source_multiplicity (q:Fin 4→ℤ) (Q:allOdd q) (n:ℕ) (b:Bool):
    (∑i:Axis,monoMultiplicity (shiftedVector q i) n b)=closedSourceMultiplicity q n b:=by
  rw [slot_pair_sum q]
  simp_rw [away_mono_count q Q n b,toward_mono_count q Q n b]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  let F:=monoFromMinimum n (baseDegree q) (decide (b=(!reference q)))
  let G:=monoFromMinimum n (baseDegree q-1) (decide (b=reference q))
  have E:(∑a:Fin 4,if (q a).natAbs=1 then F else G)=
      unitWeightCount q*F+(4-unitWeightCount q)*G:=by
    rw [Finset.sum_ite,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul]
    have C:=Finset.card_filter_add_card_filter_not (s:=(Finset.univ:Finset (Fin 4))) (fun a=>(q a).natAbs=1)
    rw [Finset.card_univ,Fintype.card_fin] at C
    have W:((Finset.univ:Finset (Fin 4)).filter (fun a=>¬(q a).natAbs=1)).card=4-unitWeightCount q:=by
      unfold unitWeightCount
      omega
    rw [W]
    rfl
  change 4*monoFromMinimum n (baseDegree q+1) (decide (b=reference q))+(∑a:Fin 4,if (q a).natAbs=1 then F else G)=_
  rw [E]
  unfold closedSourceMultiplicity F G
  omega

def closedTransverseMultiplicity (q:Fin 4→ℤ) (n:ℕ) (b:Bool):ℕ:=
  closedSourceMultiplicity q n b-
    (harmonicFromMinimum (n+1) (baseDegree q) (decide (b=reference q))+
      monoFromMinimum (n-1) (baseDegree q) (decide (b=reference q)))

theorem transverse_closed_multiplicity (q:Fin 4→ℤ) (Q:allOdd q) (n:ℕ) (b:Bool):
    transverseCartanMultiplicity b n q=closedTransverseMultiplicity q n b:=by
  rw [transverseCartanMultiplicity,true_closed_source_multiplicity q Q n b,exact_harmonic_minimum q Q b (n+1),
    mono_minimum_exact q Q (n-1) b]
  rfl

theorem actual_closed_transverse_cartan_Haar_rank (n k:ℕ) (hn:0<n) (hk:0<k)
    (q:Fin 4→ℤ) (Q:allOdd q) (r m:ℤ) (b sgn:Bool) (E:∑a:Fin 4,q a=2*r):
    Module.finrank ℂ (LinearMap.range (transverseCartanHaar b n k hk q m sgn))=
      if (k:ℤ)∣r-m then closedTransverseMultiplicity q n (if sgn then !b else b) else 0:=by
  rw [actual_signed_transverse_Cartan_Haar_rank b n k hn hk q r m sgn E,transverse_closed_multiplicity q Q]

end D4FluxActualCartanTransverseClosedMultiplicity
#print axioms AdS4CFT3.D4FluxActualCartanTransverseClosedMultiplicity.actual_closed_transverse_cartan_Haar_rank
