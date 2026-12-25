import AdS4CFT3.D4FluxActualFermionCenterVectorPointwise

/-! # Exact central character filter of genuine continuous vector-spinor fields

A nonzero continuous vector-spinor field cannot carry two
different central characters. Apply this pointwise fact to the
already proved explicit actual Fock-normal vector character,
using faithfulness of the actual finite vector field readout.
No large dependent generic rank restriction is needed.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFermionCenterHaarRanks
open D4FluxActualCentralSpinorSphere (centralField)
open D4FluxActualFermionCentralCharacter (chiralityBit)
open D4FluxActualFormCircleCharacter (phase angle deck_phase_iff)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere)
open D4FluxActualRealScalarSpinGradientNorm (Field)
open D4FluxActualAllDegreeRaritaHaarProjection (FiniteSource)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open D4FluxEightCliffordChiralRealization (Ket)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

def hasCharacter (b:Bool) (m:ℤ) (w:Axis→Field):Prop:=
  ∀i:Axis,∀n:Sphere,∀s:Ket,centralField b true (w i) n s=phase m (angle 2)*w i s n

theorem matches_zero (b:Bool) (m:ℤ):hasCharacter b m 0:=by
  intro i n s
  simp [centralField]

theorem matches_iff (b:Bool) (q m:ℤ) (w:Axis→Field) (hq:hasCharacter b q w):
    hasCharacter b m w↔(2:ℤ)∣q-m∨w=0:=by
  by_cases H:(2:ℤ)∣q-m
  · have Z:phase q (angle 2)=phase m (angle 2):=(deck_phase_iff (by decide:0<2) q m).mpr H
    constructor
    · intro _
      exact Or.inl H
    · intro _
      intro i n s
      rw [←Z]
      exact hq i n s
  · have NZ:phase q (angle 2)-phase m (angle 2)≠0:=by
      intro E
      exact H ((deck_phase_iff (by decide:0<2) q m).mp (sub_eq_zero.mp E))
    constructor
    · intro E
      apply Or.inr
      funext i s
      ext n
      have A:phase q (angle 2)*w i s n=phase m (angle 2)*w i s n:=(hq i n s).symm.trans (E i n s)
      have B:(phase q (angle 2)-phase m (angle 2))*w i s n=0:=by
        rw [sub_mul,A,sub_self]
      exact (mul_eq_zero.mp B).resolve_left NZ
    · rintro (h|h)
      · exact False.elim (H h)
      · subst w
        exact matches_zero b m

theorem negative_filter (b:Bool) (p:ℕ) (m:ℤ) (v:FiniteSource p):
    hasCharacter b m (vectorRead p v)↔(2:ℤ)∣(p:ℤ)+chiralityBit b+1-m∨v=0:=by
  have Q:hasCharacter b ((p:ℤ)+chiralityBit b+1) (vectorRead p v):=by
    intro i n s
    exact vector_negative_pointwise b p v i n s
  rw [matches_iff b _ m _ Q]
  constructor
  · rintro (h|h)
    · exact Or.inl h
    · apply Or.inr
      exact vectorRead_inj p (by rw [h,map_zero])
  · rintro (h|rfl)
    · exact Or.inl h
    · simp

theorem positive_filter (b:Bool) (p:ℕ) (m:ℤ) (v:FiniteSource p):
    hasCharacter b m (vectorNormalRead b p v)↔(2:ℤ)∣(p:ℤ)+chiralityBit b+2-m∨v=0:=by
  have Q:hasCharacter b ((p:ℤ)+chiralityBit b+2) (vectorNormalRead b p v):=by
    intro i n s
    exact vector_positive_pointwise b p v i n s
  rw [matches_iff b _ m _ Q]
  constructor
  · rintro (h|h)
    · exact Or.inl h
    · apply Or.inr
      exact vectorNormalRead_inj b p (by rw [h,map_zero])
  · rintro (h|rfl)
    · exact Or.inl h
    · simp
end D4FluxActualFermionCenterHaarRanks
#print axioms AdS4CFT3.D4FluxActualFermionCenterHaarRanks.positive_filter
