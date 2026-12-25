import AdS4CFT3.D4FluxActualOneFormNullExpansion
import AdS4CFT3.D4FluxActualOneFormCartanTotalHopf

/-! # Actual continuous geometric vector character and original one-form Hopf sum

For the true original vector field, each null slot scalar
has the four-character shifted by that actual covector.
The original scalar Hopf character is their sum, and the
actual exterior null covector transforms by its own Hopf
weight. Expanding the real vectorForm in its genuine null
covectors therefore gives the actual original form circle
character Σq, not just a congruence or a separate vector
representation model.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualOneFormCartanHopfCharacter
open D4FluxActualOneFormCartesianCoordinates (vectorForm_write)
open D4FluxActualVectorSpinCoexactBridge (vectorForm)
open D4FluxActualTensorCartanSlotRank (vectorShift)
open D4FluxActualTensorCartanVectorAction (vectorPlaneTurn actual_plane_vector_read)
open D4FluxActualTensorChargeIsolation (phase_shift)
open D4FluxActualTensorNullCoordinates (VRead VWrite VWrite_read vCoordinates)
open D4FluxActualCartanScalarHarmonicGeometry (ScalarCartanCharacter)
open D4FluxActualCartanScalarLensHaarRank (scalar_total_actual_charge)
open D4FluxActualFockPlaneWeights (slotPlaneWeight slot_plane_sum)
open D4FluxActualSpinDeckDiracCovariance (same_sign)
open D4FluxActualNullCoframeTransform (Coframe nullCov realCov weight)
open D4FluxActualNullFormBasisCharge (covector)
open D4FluxActualExteriorBasisCreation (basis_sorted)
open D4FluxActualTensorHighestHopfCharacter (coframe_reconstruct)
open D4FluxActualAmbientExteriorForms (P A Form cov basis)
open D4FluxActualAmbientHodgeStar (S exbasis)
open D4FluxActualFormHopfPullback (polyRotate exteriorRotate exteriorRotate_covector pullback circle_pullback)
open D4FluxActualFormCircleCharacter (circle phase phase_add_charge)
open D4FluxActualScalarCubicHopfSelection (Charged)
open D4FluxActualTensorPolynomialTT (VecField)
open D4FluxAmbientFormOscillator (Axis)
open scoped TensorProduct
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

abbrev real_singleton_covector:=D4FluxActualOneFormNullExpansion.real_singleton_covector
abbrev null_covector_real_sum:=D4FluxActualOneFormNullExpansion.null_covector_real_sum
abbrev actual_vectorForm_null:=D4FluxActualOneFormNullExpansion.actual_vectorForm_null

abbrev actual_vector_slot_continuous:=D4FluxActualVectorCartanSlotHopfCharacter.actual_vector_slot_continuous
abbrev actual_vector_slot_Hopf:=D4FluxActualVectorCartanSlotHopfCharacter.actual_vector_slot_Hopf

abbrev actual_oneForm_total_Hopf:=D4FluxActualOneFormCartanTotalHopf.actual_oneForm_total_Hopf

end D4FluxActualOneFormCartanHopfCharacter
#print axioms AdS4CFT3.D4FluxActualOneFormCartanHopfCharacter.actual_oneForm_total_Hopf
