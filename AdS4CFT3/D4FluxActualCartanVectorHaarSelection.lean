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

theorem true_vector_Cartan_orthogonal {b:Bool} {q r:Fin 4→ℤ} {u v:Axis→F}
    (H:vectorCartanCharacter q u) (K:vectorCartanCharacter r v) (N:q≠r):
    vectorPair b u v=0:=by
  have J:∃a:Fin 4,q a≠r a:=by by_contra E;push_neg at E;exact N (funext E)
  obtain ⟨a,E⟩:=J
  rw [actual_null_slot_Haar_pair]
  suffices Z:vectorPair b (readSlots u) (readSlots v)=0 by simp [Z]
  unfold vectorPair
  apply Finset.sum_eq_zero
  intro i _
  have Q:=(true_vector_Cartan_character q u).mp H i a
  have R:=(true_vector_Cartan_character r v).mp K i a
  apply unequal_true_plane_orthogonal ((exact_plane_character a _ _).mpr Q) ((exact_plane_character a _ _).mpr R)
  unfold shiftedVector
  omega

theorem vector_slash_read (w:Axis→F) (i:Axis):
    readSlots (fun j=>slash actual (w j)) i=slash actual (readSlots w i):=by
  simp only [readSlots,map_sum,map_smul]

theorem actual_vector_slash_Cartan {q:Fin 4→ℤ} {w:Axis→F} (H:vectorCartanCharacter q w):
    vectorCartanCharacter q (fun j=>slash actual (w j)):=by
  apply (true_vector_Cartan_character q _).mpr
  intro i
  rw [vector_slash_read]
  exact true_cartesian_torus_slash ((true_vector_Cartan_character q w).mp H i)

end D4FluxActualCartanVectorHaarSelection
#print axioms AdS4CFT3.D4FluxActualCartanVectorHaarSelection.true_vector_Cartan_orthogonal
