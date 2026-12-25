import AdS4CFT3.D4FluxActualCartanVectorPlaneCharacter
import AdS4CFT3.D4FluxActualCartanHopfProjection

/-! # Full independent vector-spinor character implies original lens selection

The true vector slot contributes twice its own weight to
the sum of the four doubled plane charges. The original
continuous ordinary spin charge of each slot is therefore
the total Cartan half-sum minus its genuine null slot
weight. The already verified actual geometric deck action
selects the entire such full-character transverse field or
annihilates it; no replacement of continuous charge with
mere modulo-k data occurs.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanVectorHopfSelection
open D4FluxActualCartanVectorPlaneCharacter (vectorCartanCharacter true_vector_Cartan_character)
open D4FluxActualCartanVectorNullTangency (shiftedVector)
open D4FluxActualCartanHopfProjection (true_total_character)
open D4FluxActualHighestSpinLensEdge (selected_of_dvd unselected_zero)
open D4FluxActualSpinVectorSlotCoordinates (readSlots writeSlots read_write write_read physicalVectorSelected vector_selected_iff)
open D4FluxActualSpinDeckDiracCovariance (same_sign)
open D4FluxActualFockPlaneWeights (slot_plane_sum slotPlaneWeight)
open D4FluxActualNullCoframeTransform (weight)
open D4FluxRaritaActualPolynomialOps (F)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000

theorem shifted_vector_half_sum (q:Fin 4→ℤ) (r:ℤ) (E:∑a:Fin 4,q a=2*r) (i:Axis):
    (∑a:Fin 4,shiftedVector q i a)=2*(r-weight i):=by
  unfold shiftedVector
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,slot_plane_sum,same_sign,E]
  ring

theorem cartan_vector_deck {q:Fin 4→ℤ} {r m:ℤ} {k:ℕ} (hk:0<k) (E:∑a:Fin 4,q a=2*r)
    {w:Axis→F} (H:vectorCartanCharacter q w) (Z:(k:ℤ)∣r-m):
    physicalVectorSelected k m w:=by
  apply (vector_selected_iff k m w).mpr
  intro i
  have Q:=(true_vector_Cartan_character q w).mp H i
  apply selected_of_dvd hk (true_total_character Q (r-weight i) (shifted_vector_half_sum q r E i))
  rw [show r-weight i-(m-weight i)=r-m by ring]
  exact Z

theorem cartan_vector_unselected_zero {q:Fin 4→ℤ} {r m:ℤ} {k:ℕ} (hk:0<k) (E:∑a:Fin 4,q a=2*r)
    {w:Axis→F} (H:vectorCartanCharacter q w) (K:physicalVectorSelected k m w) (Z:¬(k:ℤ)∣r-m):
    w=0:=by
  have W:∀i:Axis,readSlots w i=0:=by
    intro i
    have Q:=(true_vector_Cartan_character q w).mp H i
    have A:=true_total_character Q (r-weight i) (shifted_vector_half_sum q r E i)
    have B:=(vector_selected_iff k m w).mp K i
    apply unselected_zero hk A B
    rwa [show r-weight i-(m-weight i)=r-m by ring]
  rw [←write_read w,show readSlots w=(0:Axis→F) from funext W]
  funext j
  simp [writeSlots]

end D4FluxActualCartanVectorHopfSelection
#print axioms AdS4CFT3.D4FluxActualCartanVectorHopfSelection.cartan_vector_deck
#print axioms AdS4CFT3.D4FluxActualCartanVectorHopfSelection.cartan_vector_unselected_zero
