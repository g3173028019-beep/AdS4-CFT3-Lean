import AdS4CFT3.D4FluxActualTensorCartanPhysicalHaarRank
import AdS4CFT3.D4FluxActualTensorCartanLargeDeckCharacter
import AdS4CFT3.D4FluxActualTensorPhysicalFixedCharge

/-! # Exact original physical Haar TT continuous four-weight rank

For every homogeneous physical Haar TT field, use its
unique actual homogeneous TT polynomial representative.
All four finite large-level character conditions imply the
literal underlying tensor character by the concrete bounded
integer window theorem. The original Haar plane pullbacks
then carry the corresponding exact continuous geometric
four-weight. This proves equality of physical submodules,
not merely stabilized rank equality. The final rank is the
computed scalar-binomial shifted exact expression.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanPhysicalContinuousRank
open D4FluxActualTensorCartanPhysicalHaarRank (physicalJoint physical_joint_stable_rank)
open D4FluxActualTensorCartanHaarFour (haarFour)
open D4FluxActualTensorCartanHaarAction (hPlaneTurn actual_Haar_plane_intertwines)
open D4FluxActualTensorCartanLargeDeckCharacter (actual_tensor_large_deck_character)
open D4FluxActualTensorCartanStableMultiplicity (stableMultiplicity)
open D4FluxActualTensorCartanDifferential (actual_plane_tensor_harmonic)
open D4FluxActualTensorCartanPlaneAction (tensorPlaneTurn)
open D4FluxActualTensorCartanReynolds (joint_mem)
open D4FluxActualTensorExactReynolds (fixed_character)
open D4FluxActualTensorPhysicalFixedCharge (tensorRep_harmonic_inj)
open D4FluxActualTensorVectorHarmonic (h_smul)
open D4FluxActualTensorPolynomialTT
open D4FluxActualTensorHarmonicCoordinates (SH)
open D4FluxActualWeakTensorTTCompleteness (physical physical_mem_iff)
open D4FluxActualTensorHaarHarmonicLayers (HT tensorRep)
open D4FluxActualCartanOrbitalOccupations (absWeight)
open D4FluxActualFormCircleCharacter (angle phase)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 140000

def physicalContinuous (n:ℕ) (q:Fin 4→ℤ):Submodule ℂ HT:=
  physical n⊓(⨅a:Fin 4,⨅t:ℝ,LinearMap.ker ((hPlaneTurn a t).toLinearMap-phase (q a) t • LinearMap.id))

theorem physical_continuous_mem (n:ℕ) (q:Fin 4→ℤ) (v:HT):
    v∈physicalContinuous n q↔v∈physical n∧∀a:Fin 4,∀t:ℝ,hPlaneTurn a t v=phase (q a) t • v:=by
  simp [physicalContinuous,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,sub_eq_zero]

theorem polynomial_plane_of_Haar {n:ℕ} {T:Field} (H:tensorHarmonic n T) (a:Fin 4) (t:ℝ) (q:ℤ)
    (E:hPlaneTurn a t (tensorRep T)=phase q t • tensorRep T):
    tensorPlaneTurn a t T=phase q t • T:=by
  apply tensorRep_harmonic_inj (actual_plane_tensor_harmonic a t H) (fun i=>h_smul _ (H i))
  change tensorRep (tensorPlaneTurn a t T)=tensorRep (phase q t • T)
  rw [←actual_Haar_plane_intertwines,map_smul]
  exact E

theorem physical_continuous_large_joint_eq (n k:ℕ) (q:Fin 4→ℤ) (B:n+2+absWeight q<k):
    physicalContinuous n q=physicalJoint n k q:=by
  apply le_antisymm
  · intro v E
    have H:=(physical_continuous_mem _ _ _).mp E
    refine ⟨H.1,(joint_mem _ _ _ _).mpr ?_⟩
    intro a
    exact (fixed_character _ _ _ _).mpr (H.2 a (angle k))
  · intro v E
    apply (physical_continuous_mem _ _ _).mpr
    refine ⟨E.1,?_⟩
    obtain ⟨T,hT,rfl⟩:=(physical_mem_iff _ _).mp E.1
    have F:∀a:Fin 4,tensorPlaneTurn a (angle k) T=phase (q a) (angle k) • T:=by
      intro a
      apply polynomial_plane_of_Haar hT.1
      exact (fixed_character _ _ _ _).mp ((joint_mem _ _ _ _).mp E.2 a)
    have G:=actual_tensor_large_deck_character n k q B (⟨T,hT.1,hT.2.1⟩:SH n) F
    intro a t
    rw [actual_Haar_plane_intertwines,G a t,map_smul]

theorem physical_continuous_rank (n:ℕ) (q:Fin 4→ℤ):
    Module.finrank ℂ (physicalContinuous (n+2) q)=stableMultiplicity n q:=by
  let k:=n+5+absWeight q
  have B:n+4+absWeight q<k:=by unfold k;omega
  rw [physical_continuous_large_joint_eq (n+2) k q (by omega)]
  exact physical_joint_stable_rank n k q B

end D4FluxActualTensorCartanPhysicalContinuousRank
#print axioms AdS4CFT3.D4FluxActualTensorCartanPhysicalContinuousRank.physical_continuous_rank
