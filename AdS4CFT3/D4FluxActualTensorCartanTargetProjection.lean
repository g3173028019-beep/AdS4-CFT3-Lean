import AdS4CFT3.D4FluxActualTensorCartanPolynomialProjection
import AdS4CFT3.D4FluxActualCartanScalarResidueSplit

/-! # Actual scalar and one-slot vector weight target projections

For the genuine trace and normal maps, the actual scalar
and vector targets have the same full geometric Cartan
weight as the tensor argument. The literal genuine
coefficient filters therefore preserve a matching character
and annihilate a distinct one. This separates the original
physical constraints without using any generic averaging
matching interface.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanTargetProjection
open D4FluxActualTensorCartanPolynomialProjection (scalarProject)
open D4FluxActualCartanScalarHarmonicGeometry (ScalarCartanCharacter true_scalar_character)
open D4FluxActualNullScalarCartanProjection (projectCartan project_same)
open D4FluxActualCartanScalarResidueSplit (projection_others_zero)
open D4FluxActualNullCoframeTransform (polynomialInverse polynomialTransform poly_right)
open D4FluxActualTensorCartanVectorAction (vectorPlaneTurn actual_plane_vector_read)
open D4FluxActualTensorCartanSlotRank (vectorShift)
open D4FluxActualTensorChargeIsolation (phase_shift)
open D4FluxActualTensorNullCoordinates (VRead VWrite vCoordinates VRead_write VWrite_read)
open D4FluxActualFockPlaneWeights (slotPlaneWeight)
open D4FluxActualFormCircleCharacter (phase)
open D4FluxActualScalarPlaneRotation (planePoly)
open D4FluxActualTensorPolynomialTT (VecField)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxAmbientFormOscillator (Axis)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 110000

theorem scalarProject_same {q:Fin 4→ℤ} {f:P} (H:ScalarCartanCharacter q f):scalarProject q f=f:=by
  change polynomialTransform (projectCartan q (polynomialInverse f))=f
  rw [project_same ((true_scalar_character _ _).mp H),poly_right]

theorem scalarProject_other {q r:Fin 4→ℤ} {f:P} (H:ScalarCartanCharacter q f) (N:r≠q):
    scalarProject r f=0:=by
  change polynomialTransform (projectCartan r (polynomialInverse f))=0
  rw [projection_others_zero N ((true_scalar_character _ _).mp H),map_zero]

def vectorCharacter (q:Fin 4→ℤ) (v:VecField):Prop:=
  ∀a:Fin 4,∀t:ℝ,vectorPlaneTurn a t v=phase (q a) t • v

theorem scalar_slot_character {q:Fin 4→ℤ} {v:VecField} (H:vectorCharacter q v) (i:Axis):
    ScalarCartanCharacter (vectorShift q i) (VRead v i):=by
  intro a t
  have E:=congrArg (fun z:VecField=>VRead z i) (H a t)
  rw [actual_plane_vector_read,show VRead (phase (q a) t • v)=phase (q a) t • VRead v from map_smul vCoordinates _ _] at E
  exact (phase_shift _ _ _ _ _).mp E

def vectorProject (q:Fin 4→ℤ):VecField→ₗ[ℂ]VecField:=
  vCoordinates.symm.toLinearMap.comp ((LinearMap.pi (fun i:Axis=>(scalarProject (vectorShift q i)).comp (LinearMap.proj i))).comp
    vCoordinates.toLinearMap)

theorem vectorProject_read (q:Fin 4→ℤ) (v:VecField):
    VRead (vectorProject q v)=fun i=>scalarProject (vectorShift q i) (VRead v i):=by
  change vCoordinates (vCoordinates.symm (fun i=>scalarProject (vectorShift q i) (VRead v i)))=_
  rw [LinearEquiv.apply_symm_apply]

theorem vectorShift_cancel {q r:Fin 4→ℤ} (i:Axis) (N:q≠r):vectorShift q i≠vectorShift r i:=by
  intro H
  apply N
  funext a
  have E:=congrFun H a
  unfold vectorShift at E
  omega

theorem vectorProject_same {q:Fin 4→ℤ} {v:VecField} (H:vectorCharacter q v):vectorProject q v=v:=by
  apply vCoordinates.injective
  change VRead (vectorProject q v)=VRead v
  rw [vectorProject_read]
  funext i
  exact scalarProject_same (scalar_slot_character H i)

theorem vectorProject_other {q r:Fin 4→ℤ} {v:VecField} (H:vectorCharacter q v) (N:r≠q):
    vectorProject r v=0:=by
  apply vCoordinates.injective
  change VRead (vectorProject r v)=vCoordinates 0
  rw [vectorProject_read,map_zero]
  funext i
  exact scalarProject_other (scalar_slot_character H i) (vectorShift_cancel i N)

end D4FluxActualTensorCartanTargetProjection
#print axioms AdS4CFT3.D4FluxActualTensorCartanTargetProjection.vectorProject_other
