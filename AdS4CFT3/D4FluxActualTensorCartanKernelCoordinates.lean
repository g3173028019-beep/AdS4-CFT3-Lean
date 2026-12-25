import AdS4CFT3.D4FluxActualTensorCartanWeightBounds
import AdS4CFT3.D4FluxActualTensorCartanPhysicalActions

/-! # Faithful true polynomial coefficients on the original nested TT kernel

Literal inclusion of the true normal, divergence, trace and
symmetric harmonic TT kernel into the actual underlying
tensor field gives faithful actual inverse-null polynomial
coefficients. These diagonalize the checked original real
plane action and have the genuine degree bound n+4. This
small coordinate interface is separated from the previously
timed-out combined exact character projection bridge.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanKernelCoordinates
open D4FluxActualTensorRankMaps
open D4FluxActualTensorHarmonicCoordinates (SH)
open D4FluxActualTensorPolynomialTT (Field)
open D4FluxActualTensorCartanFieldCircles (Exp tensorCoord tensorCoord_apply tensor_faithful tensorFour)
open D4FluxActualTensorCartanPlaneAction (tensorWeight tensorPlaneTurn actual_plane_tensor_coeff)
open D4FluxActualTensorCartanPhysicalActions (ttFour)
open D4FluxActualTensorCartanWeightBounds (tensor_harmonic_weight_bound)
open D4FluxActualFormCircleCharacter (phase)
open D4FluxAmbientFormOscillator (Axis)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000

def asSH (n:ℕ):TTKer n→ₗ[ℂ]SH (n+2):=
  (STF (n+2)).subtype.comp ((SD n).subtype.comp (TTKer n).subtype)

def asTensor (n:ℕ):TTKer n→ₗ[ℂ]Field:=(SH (n+2)).subtype.comp (asSH n)

theorem asSH_injective (n:ℕ):Function.Injective (asSH n):=
  (STF (n+2)).subtype_injective.comp ((SD n).subtype_injective.comp (TTKer n).subtype_injective)

theorem asTensor_injective (n:ℕ):Function.Injective (asTensor n):=
  (SH (n+2)).subtype_injective.comp (asSH_injective n)

abbrev Index:Type:=(Axis×Axis)×Exp

def ttCoord (n:ℕ) (i:Index):TTKer n→ₗ[ℂ]ℂ:=(tensorCoord i).comp (asTensor n)

theorem TT_coords_faithful (n:ℕ) (T U:TTKer n) (E:∀i:Index,ttCoord n i T=ttCoord n i U):T=U:=
  asTensor_injective n (tensor_faithful _ _ E)

theorem TT_coord_plane (n:ℕ) (a:Fin 4) (t:ℝ) (T:TTKer n) (i:Index):
    ttCoord n i (((ttFour n).plane a).turn t T)=phase (tensorWeight a i.1 i.2) t*ttCoord n i T:=
  actual_plane_tensor_coeff a t (asTensor n T) i.1 i.2

theorem TT_coord_bound (n:ℕ) (T:TTKer n) (a:Fin 4) (i:Index) (N:ttCoord n i T≠0):
    (tensorWeight a i.1 i.2).natAbs≤n+4:=
  tensor_harmonic_weight_bound (n+2) (asSH n T) a i N


end D4FluxActualTensorCartanKernelCoordinates
#print axioms AdS4CFT3.D4FluxActualTensorCartanKernelCoordinates.TT_coords_faithful
#print axioms AdS4CFT3.D4FluxActualTensorCartanKernelCoordinates.TT_coord_bound
