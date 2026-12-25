import AdS4CFT3.D4FluxActualCartanScalarResidueSingleton
import AdS4CFT3.D4FluxActualTensorCartanWeightBounds

/-! # Actual large-level homogeneous tensor character is continuous

This is the direct physical specialization using the
already proved genuine homogeneous tensor coefficient bound,
the actual finite scalar integer-window uniqueness theorem,
and the original tensor geometric character iff. There is
no need for a generic new representation-space isolation
theorem: each nonzero actual tensor coefficient has its
literal four-slot total weight in the unique bounded
integer residue window, so it has precisely the desired
continuous character.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanLargeDeckCharacter
open D4FluxActualCartanScalarResidueSingleton (window_unique)
open D4FluxActualCartanScalarResidueWindow (window_mem)
open D4FluxActualTensorCartanWeightBounds (tensor_harmonic_weight_bound)
open D4FluxActualTensorCartanPlaneAction (tensorPlaneTurn coeffNull tensorWeight actual_plane_tensor_coeff)
open D4FluxActualTensorCartanCharacter (geometricTensorCartan true_tensor_Cartan_character coeffNull_smul)
open D4FluxActualTensorCartanFieldCircles (tensorCoord_apply)
open D4FluxActualTensorHarmonicCoordinates (SH)
open D4FluxActualCartanOrbitalOccupations (absWeight)
open D4FluxActualFormCircleCharacter (angle phase deck_phase_iff)
open D4FluxActualTensorPolynomialTT (Field)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 110000

theorem actual_tensor_large_deck_character (n k:ℕ) (q:Fin 4→ℤ) (B:n+2+absWeight q<k) (T:SH n)
    (E:∀a:Fin 4,tensorPlaneTurn a (angle k) T.val=phase (q a) (angle k) • T.val):
    geometricTensorCartan q T.val:=by
  apply (true_tensor_Cartan_character q T.val).mpr
  intro ij e N a
  let r:Fin 4→ℤ:=fun b=>tensorWeight b ij e
  have K:r∈D4FluxActualCartanScalarResidueWindow.weightWindow (n+2) k q:=by
    apply (window_mem _ _ _ _).mpr
    refine ⟨?_,?_⟩
    · intro b
      exact tensor_harmonic_weight_bound n T b (ij,e) (by rwa [tensorCoord_apply])
    · intro b
      have H:=congrArg (fun U:Field=>coeffNull U ij e) (E b)
      rw [actual_plane_tensor_coeff,coeffNull_smul] at H
      exact (deck_phase_iff (show 0<k by omega) _ _).mp (mul_right_cancel₀ N H)
  exact congrFun (window_unique (n+2) k q r B K) a

end D4FluxActualTensorCartanLargeDeckCharacter
#print axioms AdS4CFT3.D4FluxActualTensorCartanLargeDeckCharacter.actual_tensor_large_deck_character
