import AdS4CFT3.D4FluxActualVectorSpinContinuousCharge
import AdS4CFT3.D4FluxActualSpinVectorNormalDeck

/-! # Faithful actual full-circle vector-spinor sphere field character
The complete continuous polynomial character maps to the actual
sphere action and is recovered by faithful homogeneous restriction.
This separate bridge keeps the exact charge proof independent of
the more expensive physical evaluation elaboration.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualVectorSpinFullCircleGeometry
open D4FluxActualVectorSpinContinuousCharge (vectorCharged vector_charge_iff all_deck_iff)
open D4FluxActualSpinContinuousSpectrumCharge (totalCharged actual_slash_charge charge_implies_all_deck all_deck_implies_charge)
open D4FluxActualSpinVectorSlotCoordinates (readSlots writeSlots write_read readSlot_smul read_spin_turn spinVectorTurn physicalVectorSelected vector_selected_iff)
open D4FluxActualSpinVectorNormalDeck (read_slash normal_character_iff vectorFieldTurn physical_turn_evaluation)
open D4FluxActualSpinHarmonicDeckRank (selectedField)
open D4FluxActualTensorChargeIsolation (phase_shift)
open D4FluxActualNullCoframeTransform (weight)
open D4FluxActualFermionCentralCharacter (fockWeight)
open D4FluxActualFormCircleCharacter (phase angle)
open D4FluxActualTransverseRankFromScalarFischer (MonoVector values)
open D4FluxActualOrdinaryRankFromScalarFischer (MS_mem)
open D4FluxActualHarmonicSpinorFiniteSpace (HS_mem scalar_component)
open D4FluxActualTensorVectorHarmonic (H_mem h_smul h_sum)
open D4FluxActualTensorHighestHopfCharacter (vTurn)
open D4FluxActualTensorPolynomialTT (scalarHarmonic)
open D4FluxActualScalarWeakLensTower (scalar_harmonic_equiv)
open D4FluxActualScalarSpinNormIntertwiner (evaluated)
open D4FluxRaritaActualEulerHomogeneity (homogeneous_iff)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere eval_injective)
open D4FluxRealSpherePolynomialDensity (evalPoly eval_apply)
open D4FluxRaritaActualPolynomialOps (P F actual)
open D4FluxRaritaWeylCliffordAlgebra (Axis slash)
open D4FluxEightCliffordChiralRealization (Ket)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000

def geometricCharged (q:ℤ) (w:Axis→F):Prop:=
  ∀t:ℝ,spinVectorTurn t w=phase q t • w

theorem actual_geometric_iff (q:ℤ) (w:Axis→F):
    geometricCharged q w↔vectorCharged q w:=by
  change (∀t:ℝ,spinVectorTurn t w=phase q t • w)↔∀i:Axis,totalCharged (q-weight i) (readSlots w i)
  constructor
  · intro E i t c s
    have H:=congrArg (fun x:Axis→F=>readSlots x i c s) (E t)
    rw [read_spin_turn,readSlot_smul,Pi.smul_apply,Pi.smul_apply] at H
    have Q:=(phase_shift (E:=P) (weight i+fockWeight c s) q t _ _).mp H
    simpa only [show q-(weight i+fockWeight c s)=q-weight i-fockWeight c s by ring] using Q
  · intro E t
    have I:Function.Injective readSlots:=by
      intro v u H
      rw [←write_read v,←write_read u,H]
    apply I
    funext i c s
    rw [read_spin_turn,readSlot_smul,Pi.smul_apply,Pi.smul_apply]
    apply (phase_shift (E:=P) (weight i+fockWeight c s) q t _ _).mpr
    simpa only [show q-(weight i+fockWeight c s)=q-weight i-fockWeight c s by ring] using E i t c s


theorem slash_vector_charge {q:ℤ} {w:Axis→F} (h:vectorCharged q w):
    vectorCharged q (fun i=>slash actual (w i)):=by
  apply (vector_charge_iff _ _).mpr
  intro i
  rw [read_slash]
  exact actual_slash_charge ((vector_charge_iff _ _).mp h i)

theorem physical_normal_full_charge_iff (b:Bool) (p:ℕ) (q:ℤ) (w:MonoVector b p):
    vectorCharged q (fun i=>slash actual (values b p w i))↔vectorCharged q (values b p w):=by
  rw [all_deck_iff,all_deck_iff]
  constructor
  · intro H k hk
    exact (normal_character_iff b p k hk q w).mp (H k hk)
  · intro H k hk
    exact (normal_character_iff b p k hk q w).mpr (H k hk)


theorem value_component_harmonic (b:Bool) (p:ℕ) (w:MonoVector b p)
    (i:Axis) (s:Ket):scalarHarmonic p (values b p w i b s):=
  (H_mem p _).mp (scalar_component p _ ((HS_mem b p _).mp (w i).2.1).1 b s)

theorem spin_turn_harmonic (b:Bool) (p:ℕ) (w:MonoVector b p)
    (t:ℝ) (i:Axis) (s:Ket):scalarHarmonic p (spinVectorTurn t (values b p w) i b s):=by
  unfold spinVectorTurn vTurn
  apply h_smul
  apply h_sum
  intro j _
  rw [←smul_eq_C_mul]
  exact h_smul _ (scalar_harmonic_equiv t (value_component_harmonic b p w j s))

theorem actual_vector_full_circle_iff (b:Bool) (p:ℕ) (q:ℤ) (w:MonoVector b p):
    geometricCharged q (values b p w)↔∀t:ℝ,∀i:Axis,∀n:Sphere,∀s:Ket,
      vectorFieldTurn b t (fun j=>evaluated b (values b p w j)) i n s=
        phase q t*evaluated b (values b p w i) s n:=by
  constructor
  · intro H t i n s
    rw [←physical_turn_evaluation,H t]
    change evalPoly (phase q t • values b p w i b s) n=_
    rw [map_smul,ContinuousMap.smul_apply,smul_eq_mul]
    rfl
  · intro H t
    funext i c s
    by_cases J:c=b
    · subst c
      have U:=spin_turn_harmonic b p w t i s
      have V:=h_smul (phase q t) (value_component_harmonic b p w i s)
      apply eval_injective ((homogeneous_iff _ _).mp U.1) ((homogeneous_iff _ _).mp V.1)
      intro n
      have E:=H t i n s
      rw [←physical_turn_evaluation] at E
      change evalPoly (spinVectorTurn t (values b p w) i b s) n=
        phase q t*evalPoly (values b p w i b s) n at E
      rw [←eval_apply,←eval_apply,map_smul,ContinuousMap.smul_apply,smul_eq_mul,E]
    · have Z (j:Axis):values b p w j c s=0:=
        ((MS_mem b p _).mp (w j).2).2 c J s
      simp [spinVectorTurn,vTurn,Z]

end D4FluxActualVectorSpinFullCircleGeometry
#print axioms AdS4CFT3.D4FluxActualVectorSpinFullCircleGeometry.actual_vector_full_circle_iff
