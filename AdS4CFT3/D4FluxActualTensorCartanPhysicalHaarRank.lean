import AdS4CFT3.D4FluxActualTensorCartanHaarFour
import AdS4CFT3.D4FluxActualTensorCartanExplicitResidueRank
import AdS4CFT3.D4FluxActualTensorCartanStableMultiplicity
import AdS4CFT3.D4FluxActualTensorCompleteRank

/-! # Actual full independent Haar-tensor joint residue multiplicities

The original physical Haar TT space has the already proved
faithful original homogeneous polynomial representative.
The new actual geometric independent plane bounded actions
intertwine that same representative. Thus the physical
Haar joint character is linearly equivalent to the actual
joint polynomial kernel sector and its explicit computed
rank, at every positive cyclic level and every four-weight.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanPhysicalHaarRank
open D4FluxActualTensorCartanHaarAction
open D4FluxActualTensorCartanReynolds (FourCircle jointFixed joint_mem)
open D4FluxActualTensorCartanPhysicalActions (ttFour)
open D4FluxActualTensorCartanRankSequence (htt)
open D4FluxActualTensorCartanExplicitResidueRank (symmetricCount lowerVectorCount upperVectorCount actual_TT_explicit_residue_rank)
open D4FluxActualTensorCartanStableMultiplicity (stableMultiplicity actual_TT_stable_multiplicity)
open D4FluxActualTensorCartanPlaneAction (tensorPlaneTurn)
open D4FluxActualTensorRankMaps
open D4FluxActualTensorCompleteRank (physicalEquiv)
open D4FluxActualTensorHaarHarmonicLayers (HT tensorRep)
open D4FluxActualWeakTensorTTCompleteness (physical)
open D4FluxActualTensorExactReynolds (fixed_character)
open D4FluxActualFormCircleCharacter (angle phase)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 140000

open D4FluxActualTensorCartanHaarFour (haarFour)

def physicalJoint (n k:ℕ) (q:Fin 4→ℤ):Submodule ℂ HT:=
  physical n⊓jointFixed haarFour k q

theorem physicalEquiv_plane (n:ℕ) (a:Fin 4) (t:ℝ) (T:TTKer n):
    (physicalEquiv n (((ttFour n).plane a).turn t T)).val=hPlaneTurn a t (physicalEquiv n T).val:=by
  change tensorRep (tensorPlaneTurn a t (SDField n T.val))=hPlaneTurn a t (tensorRep (SDField n T.val))
  rw [actual_Haar_plane_intertwines]

theorem physicalEquiv_joint (n k:ℕ) (q:Fin 4→ℤ) (T:TTKer n):
    T∈jointFixed (ttFour n) k q↔(physicalEquiv n T).val∈physicalJoint (n+2) k q:=by
  constructor
  · intro E
    refine ⟨(physicalEquiv n T).2,(joint_mem _ _ _ _).mpr ?_⟩
    intro a
    apply (fixed_character _ _ _ _).mpr
    change hPlaneTurn a (angle k) (physicalEquiv n T).val=phase (q a) (angle k) • (physicalEquiv n T).val
    rw [←physicalEquiv_plane,(fixed_character _ _ _ _).mp ((joint_mem _ _ _ _).mp E a),LinearEquiv.map_smul]
    rfl
  · intro E
    apply (joint_mem _ _ _ _).mpr
    intro a
    apply (fixed_character _ _ _ _).mpr
    apply (physicalEquiv n).injective
    apply Subtype.ext
    rw [physicalEquiv_plane,LinearEquiv.map_smul]
    exact (fixed_character _ _ _ _).mp ((joint_mem _ _ _ _).mp E.2 a)

def jointHaarEquiv (n k:ℕ) (q:Fin 4→ℤ):
    jointFixed (ttFour n) k q≃ₗ[ℂ]physicalJoint (n+2) k q where
  toFun T:=⟨(physicalEquiv n T.val).val,(physicalEquiv_joint n k q T.val).mp T.2⟩
  invFun v:=⟨(physicalEquiv n).symm ⟨v.val,v.2.1⟩,(physicalEquiv_joint n k q _).mpr
    (by simp only [LinearEquiv.apply_symm_apply];exact v.2)⟩
  left_inv T:=Subtype.ext ((physicalEquiv n).symm_apply_apply T.val)
  right_inv v:=Subtype.ext (congrArg (fun x:physical (n+2)=>x.val)
    ((physicalEquiv n).apply_symm_apply ⟨v.val,v.2.1⟩))
  map_add' T U:=Subtype.ext (congrArg (fun x:physical (n+2)=>x.val) ((physicalEquiv n).toLinearMap.map_add T.val U.val))
  map_smul' c T:=Subtype.ext (congrArg (fun x:physical (n+2)=>x.val) (LinearEquiv.map_smul (physicalEquiv n) c T.val))

theorem physical_joint_explicit_rank (n:ℕ) {k:ℕ} (hk:0<k) (q:Fin 4→ℤ):
    Module.finrank ℂ (physicalJoint (n+2) k q)=symmetricCount n k q-lowerVectorCount n k q-upperVectorCount n k q:=by
  rw [←(jointHaarEquiv n k q).finrank_eq]
  exact actual_TT_explicit_residue_rank n hk q

theorem physical_joint_stable_rank (n k:ℕ) (q:Fin 4→ℤ)
    (B:n+4+D4FluxActualCartanOrbitalOccupations.absWeight q<k):
    Module.finrank ℂ (physicalJoint (n+2) k q)=stableMultiplicity n q:=by
  rw [←(jointHaarEquiv n k q).finrank_eq]
  exact actual_TT_stable_multiplicity n k q B

end D4FluxActualTensorCartanPhysicalHaarRank
#print axioms AdS4CFT3.D4FluxActualTensorCartanPhysicalHaarRank.physical_joint_explicit_rank
#print axioms AdS4CFT3.D4FluxActualTensorCartanPhysicalHaarRank.physical_joint_stable_rank
