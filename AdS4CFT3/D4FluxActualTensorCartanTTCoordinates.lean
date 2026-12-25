import AdS4CFT3.D4FluxActualTensorCartanKernelCoordinates
import AdS4CFT3.D4FluxActualTensorCartanLargeDeckCharacter
import AdS4CFT3.D4FluxActualTensorCartanPhysicalActions
import AdS4CFT3.D4FluxActualTensorCartanWeightBounds

/-! # Genuine faithful coordinates on the original nested TT kernel

Compose the actual inclusion of each physical kernel
(normal, divergence, trace, symmetric harmonic tensor)
to obtain the literal underlying original tensor field.
Its true invertible null polynomial coordinate functionals
are faithful and carry the actual diagonal plane action.
This is needed for reconstruction of the original TT kernel
by its true continuous character projections.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanTTCoordinates
open D4FluxActualTensorRankMaps
open D4FluxActualTensorHarmonicCoordinates (SH)
open D4FluxActualTensorPolynomialTT (Field)
open D4FluxActualTensorCartanFieldCircles (Exp tensorCoord tensorCoord_apply tensor_faithful tensorFour)
open D4FluxActualTensorCartanPlaneAction (tensorWeight tensorPlaneTurn actual_plane_tensor_coeff)
open D4FluxActualTensorCartanPhysicalActions (ttFour)
open D4FluxActualTensorCartanWeightBounds (tensor_harmonic_weight_bound)
open D4FluxActualTensorCartanReynolds (jointFixed joint_mem)
open D4FluxActualTensorExactReynolds (fixed_character)
open D4FluxActualTensorCartanLargeDeckCharacter (actual_tensor_large_deck_character)
open D4FluxActualTensorCartanCharacter (geometricTensorCartan)
open D4FluxActualCartanOrbitalOccupations (absWeight)
open D4FluxActualFormCircleCharacter (phase angle)
open D4FluxAmbientFormOscillator (Axis)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

abbrev asSH:=D4FluxActualTensorCartanKernelCoordinates.asSH
abbrev asTensor:=D4FluxActualTensorCartanKernelCoordinates.asTensor
abbrev asSH_injective:=D4FluxActualTensorCartanKernelCoordinates.asSH_injective
abbrev asTensor_injective:=D4FluxActualTensorCartanKernelCoordinates.asTensor_injective
abbrev Index:=D4FluxActualTensorCartanKernelCoordinates.Index
abbrev ttCoord:=D4FluxActualTensorCartanKernelCoordinates.ttCoord
abbrev TT_coords_faithful:=D4FluxActualTensorCartanKernelCoordinates.TT_coords_faithful
abbrev TT_coord_plane:=D4FluxActualTensorCartanKernelCoordinates.TT_coord_plane
abbrev TT_coord_bound:=D4FluxActualTensorCartanKernelCoordinates.TT_coord_bound

theorem true_joint_character_of_large_level (n k:ℕ) (q:Fin 4→ℤ) (B:n+4+absWeight q<k)
    (T:TTKer n) (E:T∈jointFixed (ttFour n) k q):geometricTensorCartan q (asTensor n T):=by
  apply actual_tensor_large_deck_character (n+2) k q (by omega) (asSH n T)
  intro a
  exact congrArg (asTensor n) ((fixed_character _ _ _ _).mp ((joint_mem _ _ _ _).mp E a))

end D4FluxActualTensorCartanTTCoordinates
#print axioms AdS4CFT3.D4FluxActualTensorCartanTTCoordinates.true_joint_character_of_large_level
