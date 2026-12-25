import AdS4CFT3.D4FluxActualCartanVectorWeightMinimum

/-! # Actual toward-zero and away-from-zero vector shifts of an odd Cartan weight

Each of the four planes has precisely two original null
vector slots. Classify the induced ±2 shifts by whether
they move its odd doubled charge toward or away from
zero. Their exact minimum orbital degree and true Fock
reference sign chirality are then determined with no
large-rank or asymptotic assumption. A shift through
±1 is the only exceptional case and reverses the
reference chirality.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanVectorSlotShiftData
open D4FluxActualCartanVectorWeightMinimum
  (localDegree replaceWeight local_shift replace_all_odd replace_degree_add reference_same_replace reference_flip_replace)
open D4FluxActualCartanFockMismatchCount (baseDegree positivePattern referenceChirality)
open D4FluxActualCartanSpinScalarComponents (allOdd)
open D4FluxActualCartanVectorNullTangency (shiftedVector)
open D4FluxActualNullCoframeTransform (evenAxis oddAxis)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 110000

def awaySlot (q:Fin 4→ℤ) (a:Fin 4):Axis:=
  if 0<q a then oddAxis a else evenAxis a
def towardSlot (q:Fin 4→ℤ) (a:Fin 4):Axis:=
  if 0<q a then evenAxis a else oddAxis a
def reference (q:Fin 4→ℤ):Bool:=referenceChirality (positivePattern q)

theorem away_slot_data (q:Fin 4→ℤ) (Q:allOdd q) (a:Fin 4):
    allOdd (shiftedVector q (awaySlot q a))∧
    baseDegree (shiftedVector q (awaySlot q a))=baseDegree q+1∧
    reference (shiftedVector q (awaySlot q a))=reference q:=by
  have Z:=Q a
  by_cases P:0<q a
  · rw [awaySlot,if_pos P,(local_shift q a).2]
    refine ⟨replace_all_odd Q a _ (by omega),?_,reference_same_replace q a _ (by omega)⟩
    have E:=replace_degree_add q a (q a+2)
    have W:localDegree (q a+2)=localDegree (q a)+1:=by unfold localDegree;omega
    omega
  · rw [awaySlot,if_neg P,(local_shift q a).1]
    refine ⟨replace_all_odd Q a _ (by omega),?_,reference_same_replace q a _ (by omega)⟩
    have E:=replace_degree_add q a (q a-2)
    have W:localDegree (q a-2)=localDegree (q a)+1:=by unfold localDegree;omega
    omega

theorem toward_slot_odd (q:Fin 4→ℤ) (Q:allOdd q) (a:Fin 4):
    allOdd (shiftedVector q (towardSlot q a)):=by
  have Z:=Q a
  by_cases P:0<q a
  · rw [towardSlot,if_pos P,(local_shift q a).1]
    exact replace_all_odd Q a _ (by omega)
  · rw [towardSlot,if_neg P,(local_shift q a).2]
    exact replace_all_odd Q a _ (by omega)

theorem toward_slot_large (q:Fin 4→ℤ) (Q:allOdd q) (a:Fin 4) (H:1<(q a).natAbs):
    baseDegree (shiftedVector q (towardSlot q a))=baseDegree q-1∧
      reference (shiftedVector q (towardSlot q a))=reference q:=by
  have Z:=Q a
  by_cases P:0<q a
  · rw [towardSlot,if_pos P,(local_shift q a).1]
    refine ⟨?_,reference_same_replace q a _ (by omega)⟩
    have E:=replace_degree_add q a (q a-2)
    have W:localDegree (q a-2)+1=localDegree (q a):=by unfold localDegree;omega
    omega
  · rw [towardSlot,if_neg P,(local_shift q a).2]
    refine ⟨?_,reference_same_replace q a _ (by omega)⟩
    have E:=replace_degree_add q a (q a+2)
    have W:localDegree (q a+2)+1=localDegree (q a):=by unfold localDegree;omega
    omega

theorem toward_slot_unit (q:Fin 4→ℤ) (Q:allOdd q) (a:Fin 4) (H:(q a).natAbs=1):
    baseDegree (shiftedVector q (towardSlot q a))=baseDegree q∧
      reference (shiftedVector q (towardSlot q a))=(!reference q):=by
  by_cases P:0<q a
  · rw [towardSlot,if_pos P,(local_shift q a).1]
    refine ⟨?_,reference_flip_replace q a _ (by omega)⟩
    have E:=replace_degree_add q a (q a-2)
    have W:localDegree (q a-2)=localDegree (q a):=by unfold localDegree;omega
    omega
  · rw [towardSlot,if_neg P,(local_shift q a).2]
    refine ⟨?_,reference_flip_replace q a _ (by omega)⟩
    have E:=replace_degree_add q a (q a+2)
    have W:localDegree (q a+2)=localDegree (q a):=by unfold localDegree;omega
    omega

end D4FluxActualCartanVectorSlotShiftData
#print axioms AdS4CFT3.D4FluxActualCartanVectorSlotShiftData.away_slot_data
#print axioms AdS4CFT3.D4FluxActualCartanVectorSlotShiftData.toward_slot_unit
