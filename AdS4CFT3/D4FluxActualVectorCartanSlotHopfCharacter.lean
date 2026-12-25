import AdS4CFT3.D4FluxActualTensorCartanSlotRank
import AdS4CFT3.D4FluxActualCartanScalarLensHaarRank

/-! # Original geometric vector character implies true shifted scalar Hopf slots

The actual inverse null vector slots transform under each
real plane with their literal covector phase and scalar
orbital pullback. Its independent geometric continuous
four-character therefore fixes the real scalar slot
four-character; the already checked original scalar
Hopf total is the sum minus the original covector's weight.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualVectorCartanSlotHopfCharacter
open D4FluxActualTensorCartanSlotRank (vectorShift)
open D4FluxActualTensorCartanVectorAction (vectorPlaneTurn actual_plane_vector_read)
open D4FluxActualTensorChargeIsolation (phase_shift)
open D4FluxActualTensorNullCoordinates (VRead vCoordinates)
open D4FluxActualCartanScalarHarmonicGeometry (ScalarCartanCharacter)
open D4FluxActualCartanScalarLensHaarRank (scalar_total_actual_charge)
open D4FluxActualFockPlaneWeights (slot_plane_sum)
open D4FluxActualSpinDeckDiracCovariance (same_sign)
open D4FluxActualNullCoframeTransform (weight)
open D4FluxActualFormCircleCharacter (phase)
open D4FluxActualScalarCubicHopfSelection (Charged)
open D4FluxActualTensorPolynomialTT (VecField)
open D4FluxAmbientFormOscillator (Axis)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000

theorem actual_vector_slot_continuous {q:Fin 4→ℤ} {v:VecField}
    (E:∀a:Fin 4,∀t:ℝ,vectorPlaneTurn a t v=phase (q a) t • v) (i:Axis):
    ScalarCartanCharacter (vectorShift q i) (VRead v i):=by
  intro a t
  have H:=congrArg (fun z:VecField=>VRead z i) (E a t)
  rw [actual_plane_vector_read,show VRead (phase (q a) t • v)=phase (q a) t • VRead v from map_smul vCoordinates _ _] at H
  exact (phase_shift _ _ _ _ _).mp H

theorem actual_vector_slot_Hopf {q:Fin 4→ℤ} {v:VecField}
    (E:∀a:Fin 4,∀t:ℝ,vectorPlaneTurn a t v=phase (q a) t • v) (i:Axis):
    Charged ((∑a:Fin 4,q a)-weight i) (VRead v i):=by
  have H:=scalar_total_actual_charge (actual_vector_slot_continuous E i)
  unfold vectorShift at H
  rwa [Finset.sum_sub_distrib,slot_plane_sum,same_sign] at H


end D4FluxActualVectorCartanSlotHopfCharacter
#print axioms AdS4CFT3.D4FluxActualVectorCartanSlotHopfCharacter.actual_vector_slot_Hopf
