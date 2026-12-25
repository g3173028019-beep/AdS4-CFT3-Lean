import AdS4CFT3.D4FluxActualOneFormCartanExplicitRank
import AdS4CFT3.D4FluxActualCartanScalarHarmonicGeometry

/-! # Exact continuous physical one-form Haar rank via actual scalar slot characters

The already proved actual vector joint character equivalence
decomposes a genuine homogeneous vector into its eight
shifted original scalar components. On every such component,
the checked scalar residue support and finite integer-window
uniqueness imply its exact continuous scalar character at
large level. The original actual vector read/write pullback
therefore has the exact continuous four-character, and the
actual original one-form Haar representative transports it
to the geometric continuous physical submodule. This route
uses the real scalar-slot equivalence rather than a generic
or separate vector coefficient isolation result.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualOneFormCartanPhysicalContinuousRank
open D4FluxActualOneFormCartanExplicitRank (oneStableMultiplicity actual_Haar_one_stable_rank)
open D4FluxActualOneFormCartanHaarEquiv (physicalOneEquiv physicalOneJoint physical_one_joint_mem physical_one_joint_iff)
open D4FluxActualOneFormHaarPlaneAction (oneHaarTurn actual_oneHaar_turn_vector)
open D4FluxActualVectorCartanNormalSection (Transverse transverseFour)
open D4FluxActualTensorCartanPhysicalActions (vectorHarmFour scalarHarmFour)
open D4FluxActualTensorCartanSlotRank (vectorShift actual_vector_joint_character)
open D4FluxActualTensorCartanStableMultiplicity (vector_shift_abs_bound)
open D4FluxActualTensorCartanReynolds (jointFixed joint_mem)
open D4FluxActualTensorExactReynolds (fixed_character)
open D4FluxActualTensorCartanWeightBounds (scalar_harmonic_weight_bound)
open D4FluxActualTensorCartanFieldCircles (scalarCoord_apply)
open D4FluxActualCartanScalarJointNull (exact_joint_null_support)
open D4FluxActualCartanScalarResidueSingleton (window_unique)
open D4FluxActualCartanScalarResidueWindow (window_mem)
open D4FluxActualCartanScalarHarmonicGeometry (ScalarCartanCharacter true_scalar_character)
open D4FluxActualNullScalarCartanProjection (orbitWeight)
open D4FluxActualCartanOrbitalOccupations (absWeight)
open D4FluxActualTensorCartanVectorAction (vectorPlaneTurn actual_plane_vector_read)
open D4FluxActualTensorChargedCoordinates (vCoords)
open D4FluxActualTensorChargeIsolation (phase_shift)
open D4FluxActualTensorNullCoordinates (VRead vCoordinates)
open D4FluxActualOneFormCartesianCoordinates (vectorFormLin)
open D4FluxActualVectorSpinCoexactBridge (vectorForm)
open D4FluxActualTensorVectorHarmonic (V)
open D4FluxActualHaarFormHilbertRestriction (H restrict)
open D4FluxActualCoexactFormLayers (coexactLayer)
open D4FluxActualFormCircleCharacter (phase angle)
open D4FluxActualTensorPolynomialTT (VecField)
open D4FluxAmbientFormOscillator (Axis)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000

theorem scalar_slot_character_large (d k:ℕ) (q:Fin 4→ℤ) (B:d+absWeight q<k)
    (f:D4FluxActualTensorVectorHarmonic.H d) (E:f∈jointFixed (scalarHarmFour d) k q):
    ScalarCartanCharacter q f.val:=by
  apply (true_scalar_character _ _).mpr
  intro e N
  apply window_unique d k q (orbitWeight e) B
  apply (window_mem _ _ _ _).mpr
  refine ⟨?_,(exact_joint_null_support d (show 0<k by omega) q f).mp E e N⟩
  intro a
  exact scalar_harmonic_weight_bound d f a e (by rwa [scalarCoord_apply])

theorem actual_vector_slots_continuous (d k:ℕ) (q:Fin 4→ℤ) (B:d+1+absWeight q<k)
    (v:V d) (E:v∈jointFixed (vectorHarmFour d) k q):
    ∀a:Fin 4,∀t:ℝ,vectorPlaneTurn a t v.val=phase (q a) t • v.val:=by
  intro a t
  apply D4FluxActualTensorHopfGroup.VRead_inj
  funext i
  rw [actual_plane_vector_read,show VRead (phase (q a) t • v.val)=phase (q a) t • VRead v.val from map_smul vCoordinates _ _]
  have H:=scalar_slot_character_large d k (vectorShift q i)
    (by have W:=vector_shift_abs_bound q i;omega) (vCoords d v i)
    ((actual_vector_joint_character d k q v).mp E i)
  exact (phase_shift _ _ _ _ _).mpr (H a t)

def physicalOneContinuous (n:ℕ) (q:Fin 4→ℤ):Submodule ℂ (H 1):=
  coexactLayer n 1⊓(⨅a:Fin 4,⨅t:ℝ,LinearMap.ker ((oneHaarTurn a t).toLinearMap-phase (q a) t • LinearMap.id))

theorem actual_one_continuous_mem (n:ℕ) (q:Fin 4→ℤ) (u:H 1):
    u∈physicalOneContinuous n q↔u∈coexactLayer n 1∧∀a:Fin 4,∀t:ℝ,oneHaarTurn a t u=phase (q a) t • u:=by
  simp [physicalOneContinuous,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,sub_eq_zero]

theorem underlying_vector_joint (n k:ℕ) (q:Fin 4→ℤ) (v:Transverse n)
    (E:v∈jointFixed (transverseFour n) k q):
    v.val.val∈jointFixed (vectorHarmFour (n+1)) k q:=by
  apply (joint_mem _ _ _ _).mpr
  intro a
  apply (fixed_character _ _ _ _).mpr
  exact congrArg (fun w:Transverse n=>w.val.val)
    ((fixed_character _ _ _ _).mp ((joint_mem _ _ _ _).mp E a))

theorem actual_one_continuous_large_joint_eq (n k:ℕ) (q:Fin 4→ℤ) (B:n+2+absWeight q<k):
    physicalOneContinuous n q=physicalOneJoint n k q:=by
  apply le_antisymm
  · intro u E
    have H:=(actual_one_continuous_mem _ _ _).mp E
    exact (physical_one_joint_mem _ _ _ _).mpr ⟨H.1,fun a=>H.2 a (angle k)⟩
  · intro u E
    let v:Transverse n:=(physicalOneEquiv n).symm ⟨u,E.1⟩
    have R:(physicalOneEquiv n v).val=u:=congrArg Subtype.val ((physicalOneEquiv n).apply_symm_apply ⟨u,E.1⟩)
    have H:v∈jointFixed (transverseFour n) k q:=(physical_one_joint_iff _ _ _ _).mpr (by rw [R];exact E)
    have G:=actual_vector_slots_continuous (n+1) k q (by omega) v.val.val (underlying_vector_joint n k q v H)
    apply (actual_one_continuous_mem _ _ _).mpr
    refine ⟨E.1,?_⟩
    intro a t
    rw [←R]
    change oneHaarTurn a t (restrict 1 (vectorForm v.val.val.val))=phase (q a) t • restrict 1 (vectorForm v.val.val.val)
    rw [actual_oneHaar_turn_vector,G a t]
    change restrict 1 (vectorFormLin (phase (q a) t • v.val.val.val))=_
    rw [map_smul,map_smul]
    rfl

theorem actual_one_continuous_rank (n:ℕ) (q:Fin 4→ℤ):
    Module.finrank ℂ (physicalOneContinuous n q)=oneStableMultiplicity n q:=by
  let k:=n+3+absWeight q
  have B:n+2+absWeight q<k:=by unfold k;omega
  rw [actual_one_continuous_large_joint_eq n k q B]
  exact actual_Haar_one_stable_rank n k q B

end D4FluxActualOneFormCartanPhysicalContinuousRank
#print axioms AdS4CFT3.D4FluxActualOneFormCartanPhysicalContinuousRank.actual_one_continuous_rank
