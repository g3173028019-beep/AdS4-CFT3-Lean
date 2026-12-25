import AdS4CFT3.D4FluxActualCartanScalarResidueSingleton
import AdS4CFT3.D4FluxActualTensorCartanWeightBounds

/-! # Actual continuous one-slot vector Cartan geometric character

The original invertible one-slot null polynomial coordinates
separate true vector fields. Their true diagonal coefficient
phase computes the original real geometric continuous
character, in both directions. For homogeneous harmonic
vectors the already proved degree bound and concrete finite
integer-window uniqueness isolate that original continuous
character from sufficiently large joint cyclic phases.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualVectorCartanContinuousCharacter
open D4FluxActualTensorCartanVectorAction (vectorPlaneTurn vectorCoeff vectorWeight actual_plane_vector_coeff)
open D4FluxActualTensorCartanFieldCircles (vectorCoord vectorCoord_apply vector_faithful)
open D4FluxActualTensorCartanWeightBounds (vector_harmonic_weight_bound)
open D4FluxActualCartanScalarResidueSingleton (window_unique)
open D4FluxActualCartanScalarResidueWindow (window_mem)
open D4FluxActualCartanOrbitalOccupations (absWeight)
open D4FluxActualTensorVectorHarmonic (V)
open D4FluxActualTensorPolynomialTT (VecField)
open D4FluxActualScalarChargeCubicDictionary (phase_distinguishes)
open D4FluxActualFormCircleCharacter (phase angle deck_phase_iff)
open D4FluxAmbientFormOscillator (Axis)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

def geometricVectorCartan (q:Fin 4→ℤ) (v:VecField):Prop:=
  ∀a:Fin 4,∀t:ℝ,vectorPlaneTurn a t v=phase (q a) t • v

def vectorCartanSupport (q:Fin 4→ℤ) (v:VecField):Prop:=
  ∀i:Axis,∀e:Axis→₀ℕ,vectorCoeff v i e≠0→∀a:Fin 4,vectorWeight a i e=q a

theorem vectorCoeff_smul (c:ℂ) (v:VecField) (i:Axis) (e:Axis→₀ℕ):
    vectorCoeff (c • v) i e=c*vectorCoeff v i e:=by
  rw [←vectorCoord_apply,←vectorCoord_apply,map_smul,smul_eq_mul]

theorem actual_vector_continuous_character (q:Fin 4→ℤ) (v:VecField):
    geometricVectorCartan q v↔vectorCartanSupport q v:=by
  constructor
  · intro H i e N a
    apply phase_distinguishes
    intro t
    have E:=congrArg (fun w:VecField=>vectorCoeff w i e) (H a t)
    rw [actual_plane_vector_coeff,vectorCoeff_smul] at E
    exact mul_right_cancel₀ N E
  · intro H a t
    apply vector_faithful
    intro i
    rw [vectorCoord_apply,vectorCoord_apply,actual_plane_vector_coeff,vectorCoeff_smul]
    by_cases N:vectorCoeff v i.1 i.2=0
    · simp [N]
    · rw [H _ _ N a]

theorem actual_vector_large_deck_character (n k:ℕ) (q:Fin 4→ℤ) (B:n+1+absWeight q<k) (v:V n)
    (E:∀a:Fin 4,vectorPlaneTurn a (angle k) v.val=phase (q a) (angle k) • v.val):
    geometricVectorCartan q v.val:=by
  apply (actual_vector_continuous_character q v.val).mpr
  intro i e N a
  let r:Fin 4→ℤ:=fun b=>vectorWeight b i e
  have K:r∈D4FluxActualCartanScalarResidueWindow.weightWindow (n+1) k q:=by
    apply (window_mem _ _ _ _).mpr
    refine ⟨?_,?_⟩
    · intro b
      exact vector_harmonic_weight_bound n v b (i,e) (by rwa [vectorCoord_apply])
    · intro b
      have H:=congrArg (fun w:VecField=>vectorCoeff w i e) (E b)
      rw [actual_plane_vector_coeff,vectorCoeff_smul] at H
      exact (deck_phase_iff (show 0<k by omega) _ _).mp (mul_right_cancel₀ N H)
  exact congrFun (window_unique (n+1) k q r B K) a

end D4FluxActualVectorCartanContinuousCharacter
#print axioms AdS4CFT3.D4FluxActualVectorCartanContinuousCharacter.actual_vector_large_deck_character
