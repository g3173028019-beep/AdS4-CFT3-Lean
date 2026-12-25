import AdS4CFT3.D4FluxActualCartanVectorHaarPairing
import AdS4CFT3.D4FluxActualCartanVectorPlaneCharacter
import AdS4CFT3.D4FluxActualSpinPlaneDiracGeometry

/-! # True geometric four-Cartan vector-spinor Haar orthogonality

The actual real vector/Spin plane turn is unitary: in
each genuine null coframe slot, its extra orbital factor
has unit norm and the already checked physical Spin field
turn preserves the actual Haar pairing. The true original
Cartesian vector pairing is exactly twice the shifted-slot
pair. Thus two different independent Cartan characters are
genuinely orthogonal even at coinciding total Hopf charge.
Normal slash preserves each true vector Cartan character.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanVectorHaarSelection
open D4FluxActualCartanVectorHaarPairing (actual_null_slot_Haar_pair)
open D4FluxActualTransverseReflectionHaar (vectorPair)
open D4FluxActualCartanVectorPlaneAction (vectorPlaneTurn read_plane_turn)
open D4FluxActualCartanVectorPlaneCharacter (vectorCartanCharacter true_vector_Cartan_character)
open D4FluxActualCartanVectorNullTangency (shiftedVector)
open D4FluxActualSpinPlaneHaarSelection (eval_scaled actual_field_turn_eval fieldPair_scale halfPhase_norm actual_plane_unitary unequal_true_plane_orthogonal)
open D4FluxActualSpinPlaneCoefficientAction (twice_halfPhase exact_plane_character)
open D4FluxActualSpinPlaneDiracGeometry (true_cartesian_torus_slash)
open D4FluxActualFockPlaneWeights (slotPlaneWeight)
open D4FluxActualFormCircleCharacter (phase)
open D4FluxActualScalarSpinNormIntertwiner (evaluated)
open D4FluxActualSpinVectorSlotCoordinates (readSlots)
open D4FluxRaritaActualPolynomialOps (F actual)
open D4FluxRaritaWeylCliffordAlgebra (Axis slash)
open D4FluxActualRealScalarSpinGradientNorm (fieldPair)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

theorem slot_field_unitary (b:Bool) (a:Fin 4) (t:ℝ) (u v:Axis→F) (i:Axis):
    fieldPair (evaluated b (readSlots (vectorPlaneTurn a t u) i))
      (evaluated b (readSlots (vectorPlaneTurn a t v) i))=
      fieldPair (evaluated b (readSlots u i)) (evaluated b (readSlots v i)):=by
  rw [read_plane_turn,read_plane_turn]
  change fieldPair (evaluated b (phase (slotPlaneWeight a i) t • D4FluxActualSpinPlaneCoefficientAction.planeAction a t (readSlots u i)))
    (evaluated b (phase (slotPlaneWeight a i) t • D4FluxActualSpinPlaneCoefficientAction.planeAction a t (readSlots v i)))=_
  rw [eval_scaled,eval_scaled,fieldPair_scale]
  have E:star (phase (slotPlaneWeight a i) t)*phase (slotPlaneWeight a i) t=1:=by
    rw [←twice_halfPhase,halfPhase_norm]
  rw [E,one_mul,actual_field_turn_eval,actual_field_turn_eval,actual_plane_unitary]

theorem actual_vector_plane_unitary (b:Bool) (a:Fin 4) (t:ℝ) (u v:Axis→F):
    vectorPair b (vectorPlaneTurn a t u) (vectorPlaneTurn a t v)=vectorPair b u v:=by
  calc
    _=2*vectorPair b (readSlots (vectorPlaneTurn a t u)) (readSlots (vectorPlaneTurn a t v)):=
      actual_null_slot_Haar_pair b _ _
    _=2*vectorPair b (readSlots u) (readSlots v):=by
      apply congrArg (fun z:ℂ=>2*z)
      exact Finset.sum_congr rfl fun i _=>slot_field_unitary b a t u v i
    _=_:=(actual_null_slot_Haar_pair b u v).symm

end D4FluxActualCartanVectorHaarSelection
#print axioms AdS4CFT3.D4FluxActualCartanVectorHaarSelection.actual_vector_plane_unitary
