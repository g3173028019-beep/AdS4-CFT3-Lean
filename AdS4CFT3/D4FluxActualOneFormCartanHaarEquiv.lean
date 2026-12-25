import AdS4CFT3.D4FluxActualOneFormTransverseEquiv
import AdS4CFT3.D4FluxActualOneFormHaarPlaneAction

/-! # Actual original coexact one-form Haar layer and four-plane character

The polynomial transverse vector kernel is genuinely
equivalent to the original tangent harmonic one-form.
Original Haar restriction is injective on the actual
homogeneous grade-one polynomial form and surjective to
the previously verified original coexact one-form Haar
layer. The actual singleton geometric plane action
intertwines the very same underlying vector, identifying
the physical Haar joint finite character with the genuine
original polynomial transverse joint character.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualOneFormCartanHaarEquiv
open D4FluxActualVectorCartanNormalSection (Transverse transverseFour)
open D4FluxActualOneFormTransverseEquiv (oneFormEquiv)
open D4FluxActualOneFormHaarPlaneAction (oneHaarTurn actual_oneHaar_turn_vector)
open D4FluxActualVectorSpinCoexactBridge (vectorForm)
open D4FluxActualTensorCartanVectorAction (vectorPlaneTurn)
open D4FluxActualTensorCartanReynolds (jointFixed joint_mem)
open D4FluxActualTensorExactReynolds (fixed_character)
open D4FluxActualCoexactFormLayers (coexactLayer finite_layer_exact)
open D4FluxActualHaarFormHilbertRestriction (H restrict restrict_injective_hom)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxAmbientTangentialHarmonicFormLift (tangentHarmonic tangent_mem)
open D4FluxActualFormCircleCharacter (phase angle)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

def tangentHaarMap (n:ℕ):tangentHarmonic actual ((n+1:ℕ):ℂ) 1→ₗ[ℂ]coexactLayer n 1 where
  toFun T:=⟨restrict 1 T.val,by rw [finite_layer_exact n 0];exact ⟨T.val,T.2,rfl⟩⟩
  map_add' T U:=Subtype.ext (map_add (restrict 1) T.val U.val)
  map_smul' c T:=Subtype.ext (map_smul (restrict 1) c T.val)

theorem tangentHaar_injective (n:ℕ):Function.Injective (tangentHaarMap n):=by
  intro T U E
  have D:=(tangent_mem actual _ _ _).mp T.2
  have F:=(tangent_mem actual _ _ _).mp U.2
  exact Subtype.ext (restrict_injective_hom (n+1) 1 D.1.1.1 F.1.1.1 D.1.1.2 F.1.1.2 (congrArg Subtype.val E))

theorem tangentHaar_surjective (n:ℕ):Function.Surjective (tangentHaarMap n):=by
  intro v
  let w:H 1:=v.val
  have H0:w∈coexactLayer n 1:=v.2
  have H:w∈D4FluxActualHaarWeakTangentFormSpectrum.physicalLayer 0 (n+1):=by
    exact (finite_layer_exact n 0) ▸ H0
  obtain ⟨T,P,E⟩:=H
  exact ⟨⟨T,P⟩,Subtype.ext E⟩

def physicalOneEquiv (n:ℕ):Transverse n≃ₗ[ℂ]coexactLayer n 1:=
  (oneFormEquiv n).trans (LinearEquiv.ofBijective (tangentHaarMap n) ⟨tangentHaar_injective n,tangentHaar_surjective n⟩)

theorem original_oneHaar_plane (n:ℕ) (a:Fin 4) (t:ℝ) (v:Transverse n):
    (physicalOneEquiv n (((transverseFour n).plane a).turn t v)).val=oneHaarTurn a t (physicalOneEquiv n v).val:=by
  change restrict 1 (vectorForm (vectorPlaneTurn a t v.val.val.val))=oneHaarTurn a t (restrict 1 (vectorForm v.val.val.val))
  rw [actual_oneHaar_turn_vector]

def physicalOneJoint (n k:ℕ) (q:Fin 4→ℤ):Submodule ℂ (H 1):=
  coexactLayer n 1⊓(⨅a:Fin 4,LinearMap.ker ((oneHaarTurn a (angle k)).toLinearMap-phase (q a) (angle k) • LinearMap.id))

theorem physical_one_joint_mem (n k:ℕ) (q:Fin 4→ℤ) (v:H 1):
    v∈physicalOneJoint n k q↔v∈coexactLayer n 1∧∀a:Fin 4,oneHaarTurn a (angle k) v=phase (q a) (angle k) • v:=by
  simp [physicalOneJoint,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,sub_eq_zero]

theorem physical_one_joint_iff (n k:ℕ) (q:Fin 4→ℤ) (v:Transverse n):
    v∈jointFixed (transverseFour n) k q↔(physicalOneEquiv n v).val∈physicalOneJoint n k q:=by
  constructor
  · intro E
    apply (physical_one_joint_mem _ _ _ _).mpr
    refine ⟨(physicalOneEquiv n v).2,?_⟩
    intro a
    rw [←original_oneHaar_plane,(fixed_character _ _ _ _).mp ((joint_mem _ _ _ _).mp E a),LinearEquiv.map_smul]
    rfl
  · intro E
    apply (joint_mem _ _ _ _).mpr
    intro a
    apply (fixed_character _ _ _ _).mpr
    apply (physicalOneEquiv n).injective
    apply Subtype.ext
    rw [original_oneHaar_plane,LinearEquiv.map_smul]
    exact ((physical_one_joint_mem _ _ _ _).mp E).2 a

def jointOneHaarEquiv (n k:ℕ) (q:Fin 4→ℤ):
    jointFixed (transverseFour n) k q≃ₗ[ℂ]physicalOneJoint n k q where
  toFun v:=⟨(physicalOneEquiv n v.val).val,(physical_one_joint_iff n k q v.val).mp v.2⟩
  invFun v:=⟨(physicalOneEquiv n).symm ⟨v.val,v.2.1⟩,(physical_one_joint_iff n k q _).mpr
    (by simp only [LinearEquiv.apply_symm_apply];exact v.2)⟩
  left_inv v:=Subtype.ext ((physicalOneEquiv n).symm_apply_apply v.val)
  right_inv v:=Subtype.ext (congrArg (fun x:coexactLayer n 1=>x.val)
    ((physicalOneEquiv n).apply_symm_apply ⟨v.val,v.2.1⟩))
  map_add' u v:=Subtype.ext (congrArg (fun x:coexactLayer n 1=>x.val) ((physicalOneEquiv n).toLinearMap.map_add u.val v.val))
  map_smul' c v:=Subtype.ext (congrArg (fun x:coexactLayer n 1=>x.val) (LinearEquiv.map_smul (physicalOneEquiv n) c v.val))

end D4FluxActualOneFormCartanHaarEquiv
#print axioms AdS4CFT3.D4FluxActualOneFormCartanHaarEquiv.jointOneHaarEquiv
