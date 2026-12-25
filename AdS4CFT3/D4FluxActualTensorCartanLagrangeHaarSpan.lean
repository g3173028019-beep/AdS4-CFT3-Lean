import AdS4CFT3.D4FluxActualTensorCartanKernelLagrange
import AdS4CFT3.D4FluxActualTensorCartanPhysicalContinuousRank
import AdS4CFT3.D4FluxActualTensorCompleteRank

/-! # True physical TT Haar Cartan completeness from the invariant-kernel decomposition

Use the established equivalence between the original nested
TT kernel and the original physical Haar tensor layer. The
literal Lagrange interpolation on that original kernel
splits every vector into true continuous geometric plane
characters, whose original sphere restrictions intertwine
all four actual rotations. This proves completeness on the
actual physical layer and then on the weak Hilbert space,
without a numerical dimension argument.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanLagrangeHaarSpan
open D4FluxActualTensorCartanKernelLagrange (ttProject actual_ttProject_character actual_TT_full_lagrange_sum)
open D4FluxActualTensorCartanKernelCoordinates (asTensor)
open D4FluxActualTensorCartanPhysicalContinuousRank (physicalContinuous physical_continuous_mem)
open D4FluxActualTensorCartanHaarAction (hPlaneTurn actual_Haar_plane_intertwines)
open D4FluxActualFormCircleCharacter (phase)
open D4FluxActualTensorCompleteRank (physicalEquiv)
open D4FluxActualCartanScalarResidueWindow (weightBox)
open D4FluxActualTensorRankMaps (TTKer)
open D4FluxActualTensorHaarHarmonicLayers (HT tensorRep)
open D4FluxActualWeakTensorTTCompleteness (physical physical_complete)
open D4FluxActualTensorWeakTests (weakTT)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

def haarProject (n:ℕ) (q:Fin 4→ℤ):TTKer n→ₗ[ℂ]HT:=
  (physical (n+2)).subtype.comp ((physicalEquiv n).toLinearMap.comp (ttProject n q))

theorem haarProject_character (n:ℕ) (q:Fin 4→ℤ) (Q:q∈weightBox (n+4)) (T:TTKer n):
    haarProject n q T∈physicalContinuous (n+2) q:=by
  apply (physical_continuous_mem _ _ _).mpr
  refine ⟨((physicalEquiv n) (ttProject n q T)).2,?_⟩
  intro a t
  change hPlaneTurn a t (tensorRep (asTensor n (ttProject n q T)))=phase (q a) t • tensorRep (asTensor n (ttProject n q T))
  rw [actual_Haar_plane_intertwines,actual_ttProject_character n q Q T a t,map_smul]

theorem original_Haar_lagrange_sum {n:ℕ} {v:HT} (V:v∈physical (n+2)):
    ∃F:(Fin 4→ℤ)→HT,(∀q∈weightBox (n+4),F q∈physicalContinuous (n+2) q)∧
      (∑q∈weightBox (n+4),F q)=v:=by
  let T:TTKer n:=(physicalEquiv n).symm ⟨v,V⟩
  refine ⟨fun q=>haarProject n q T,fun q Q=>haarProject_character n q Q T,?_⟩
  let L:TTKer n→ₗ[ℂ]HT:=(physical (n+2)).subtype.comp (physicalEquiv n).toLinearMap
  change (∑q∈weightBox (n+4),L (ttProject n q T))=v
  rw [←map_sum,actual_TT_full_lagrange_sum]
  change ((physicalEquiv n) ((physicalEquiv n).symm ⟨v,V⟩):HT)=v
  rw [LinearEquiv.apply_symm_apply]

theorem actual_physical_cartan_lagrange_span (n:ℕ):
    (⨆q:Fin 4→ℤ,physicalContinuous (n+2) q)=physical (n+2):=by
  apply le_antisymm
  · exact iSup_le (fun q=>inf_le_left)
  · intro v V
    obtain ⟨F,H,E⟩:=original_Haar_lagrange_sum V
    rw [←E]
    apply Submodule.sum_mem
    intro q Q
    exact (le_iSup (fun q=>physicalContinuous (n+2) q) q) (H q Q)

theorem actual_weak_TT_Cartan_lagrange_complete:
    (⨆n:ℕ,⨆q:Fin 4→ℤ,physicalContinuous (n+2) q).topologicalClosure=weakTT:=by
  simp_rw [actual_physical_cartan_lagrange_span]
  exact physical_complete

end D4FluxActualTensorCartanLagrangeHaarSpan
#print axioms AdS4CFT3.D4FluxActualTensorCartanLagrangeHaarSpan.actual_weak_TT_Cartan_lagrange_complete
