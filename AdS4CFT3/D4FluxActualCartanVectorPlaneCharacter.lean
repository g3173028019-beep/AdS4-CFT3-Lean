import AdS4CFT3.D4FluxActualCartanVectorPlaneAction
import AdS4CFT3.D4FluxActualCartanVectorNullTangency

/-! # Actual vector-spinor geometric character equals shifted slot characters

The original true real vector/Spin rotational action is an
eigencharacter of the full four-weight torus exactly when
each genuine null vector slot has its actual Spin weight
shifted by twice the slot's orbital weight in each plane.
The inverse slot transform is exact, so no label-only
physical identification is needed.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanVectorPlaneCharacter
open D4FluxActualCartanVectorPlaneAction (vectorPlaneTurn read_plane_turn)
open D4FluxActualCartanVectorNullTangency (shiftedVector)
open D4FluxActualCartanOrdinaryFischerSpaces (CartanCharge cartanField)
open D4FluxActualSpinVectorSlotCoordinates (readSlots writeSlots read_write write_read readSlot_smul)
open D4FluxActualSpinPlaneCoefficientAction (planeAction twice_halfPhase halfPhase_add)
open D4FluxActualFockPlaneSpinTurn (halfPhase)
open D4FluxActualFockPlaneWeights (slotPlaneWeight)
open D4FluxRaritaActualPolynomialOps (F)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000

def vectorCartanCharacter (q:Fin 4→ℤ) (w:Axis→F):Prop:=
  ∀a:Fin 4,∀t:ℝ,vectorPlaneTurn a t w=halfPhase (q a) t • w

theorem halfPhase_nonzero (q:ℤ) (t:ℝ):halfPhase q t≠0:=Complex.exp_ne_zero _

theorem halfPhase_shift {q d:ℤ} {t:ℝ} {u v:F}:
    halfPhase d t • u=halfPhase q t • v↔u=halfPhase (q-d) t • v:=by
  have E:halfPhase d t • (halfPhase (q-d) t • v)=halfPhase q t • v:=by
    rw [smul_smul,←halfPhase_add,show d+(q-d)=q by ring]
  rw [←E]
  exact (smul_right_injective F (halfPhase_nonzero d t)).eq_iff

theorem true_vector_Cartan_character (q:Fin 4→ℤ) (w:Axis→F):
    vectorCartanCharacter q w↔∀i:Axis,CartanCharge (shiftedVector q i) (readSlots w i):=by
  constructor
  · intro H i a t
    have E:=congrArg (fun z:Axis→F=>readSlots z i) (H a t)
    rw [read_plane_turn,readSlot_smul] at E
    change D4FluxActualFormCircleCharacter.phase (slotPlaneWeight a i) t • planeAction a t (readSlots w i)=halfPhase (q a) t • readSlots w i at E
    rw [←twice_halfPhase] at E
    exact (halfPhase_shift.mp E)
  · intro H a t
    have I:Function.Injective readSlots:=fun u v E=>by
      have W:=congrArg writeSlots E
      simpa only [write_read] using W
    apply I
    funext i
    rw [read_plane_turn,readSlot_smul]
    change D4FluxActualFormCircleCharacter.phase (slotPlaneWeight a i) t • planeAction a t (readSlots w i)=halfPhase (q a) t • readSlots w i
    rw [←twice_halfPhase]
    exact halfPhase_shift.mpr (H i a t)

end D4FluxActualCartanVectorPlaneCharacter
#print axioms AdS4CFT3.D4FluxActualCartanVectorPlaneCharacter.true_vector_Cartan_character
