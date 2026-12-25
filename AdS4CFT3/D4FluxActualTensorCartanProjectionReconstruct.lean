import AdS4CFT3.D4FluxActualTensorCartanPolynomialProjection
import AdS4CFT3.D4FluxActualCartanScalarResidueWindow

/-! # Actual finite full-Cartan tensor coefficient reconstruction

A genuine harmonic symmetric tensor's nonzero coefficients
have each four-plane weight in the checked finite degree
box of bound n+2. Sum the literal true original coefficient
projections over this finite integer box. At every genuine
original coefficient exactly its own integer weight occurs,
so the actual original tensor is reconstructed. This route
does not use a generic cyclic averaging matching lemma.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanProjectionReconstruct
open D4FluxActualTensorCartanPolynomialProjection (tensorProject actual_tensorProject_coeff)
open D4FluxActualTensorCartanCharacter (actual_tensor_coeff_injective)
open D4FluxActualTensorCartanFieldCircles (tensorCoord tensorCoord_apply)
open D4FluxActualTensorCartanPlaneAction (coeffNull tensorWeight)
open D4FluxActualTensorCartanWeightBounds (tensor_harmonic_weight_bound)
open D4FluxActualCartanScalarResidueWindow (weightBox box_mem_iff)
open D4FluxActualTensorHarmonicCoordinates (SH)
open D4FluxActualTensorPolynomialTT (Field)
open D4FluxAmbientFormOscillator (Axis)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 110000

theorem actual_tensor_full_projection_sum (n:ℕ) (T:SH n):
    (∑q∈weightBox (n+2),tensorProject q T.val)=T.val:=by
  classical
  apply actual_tensor_coeff_injective
  intro ij e
  change tensorCoord (ij,e) (∑q∈weightBox (n+2),tensorProject q T.val)=tensorCoord (ij,e) T.val
  rw [map_sum]
  simp only [tensorCoord_apply,actual_tensorProject_coeff]
  by_cases Z:coeffNull T.val ij e=0
  · simp [Z]
  · let r:Fin 4→ℤ:=fun a=>tensorWeight a ij e
    have B:r∈weightBox (n+2):=by
      apply (box_mem_iff _ _).mpr
      intro a
      exact tensor_harmonic_weight_bound n T a (ij,e) (by rwa [tensorCoord_apply])
    rw [Finset.sum_eq_single r]
    · simp [r]
    · intro q _ H
      exact if_neg (Ne.symm H)
    · intro E
      exact (E B).elim

end D4FluxActualTensorCartanProjectionReconstruct
#print axioms AdS4CFT3.D4FluxActualTensorCartanProjectionReconstruct.actual_tensor_full_projection_sum
