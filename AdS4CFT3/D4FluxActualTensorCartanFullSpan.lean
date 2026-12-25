import AdS4CFT3.D4FluxActualTensorCartanTTProjectionKernel
import AdS4CFT3.D4FluxActualTensorCartanLensHaarRank
import AdS4CFT3.D4FluxActualTensorCartanHaarOrthogonality

/-! # Genuine full physical TT Cartan span and weak closure

The original actual TT polynomial representative is the
literal finite sum of its true homogeneous Cartan projections.
Each term satisfies the original TT equations and genuine
continuous geometric plane character. Its actual Haar
restriction is therefore in the original physical
four-character sector. This proves completeness of the true
continuous Cartan refinement of every physical mass layer,
and of the original weak physical TT Haar space.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanFullSpan
open D4FluxActualTensorCartanTTProjectionKernel (actual_projected_tensor_TT)
open D4FluxActualTensorCartanProjectionReconstruct (actual_tensor_full_projection_sum)
open D4FluxActualTensorCartanPolynomialProjection (tensorProject actual_tensorProject_character)
open D4FluxActualTensorCartanPhysicalContinuousRank (physicalContinuous physical_continuous_mem)
open D4FluxActualTensorCartanHaarAction (actual_Haar_plane_intertwines)
open D4FluxActualCartanScalarResidueWindow (weightBox)
open D4FluxActualTensorHarmonicCoordinates (SH)
open D4FluxActualTensorPolynomialTT (Field tensorTT)
open D4FluxActualTensorHaarHarmonicLayers (HT tensorRep)
open D4FluxActualWeakTensorTTCompleteness (physical physical_mem_iff physical_complete weakTT)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

theorem original_project_Haar_character {n:ℕ} {T:Field} (H:tensorTT n T) (q:Fin 4→ℤ) (Q:q∈weightBox (n+2)):
    tensorRep (tensorProject q T)∈physicalContinuous n q:=by
  apply (physical_continuous_mem _ _ _).mpr
  refine ⟨(physical_mem_iff _ _).mpr ⟨tensorProject q T,actual_projected_tensor_TT H q Q,rfl⟩,?_⟩
  intro a t
  rw [actual_Haar_plane_intertwines,actual_tensorProject_character q T a t,map_smul]

theorem actual_Haar_projection_sum {n:ℕ} {v:HT} (V:v∈physical n):
    ∃F:(Fin 4→ℤ)→HT,(∀q∈weightBox (n+2),F q∈physicalContinuous n q)∧
      (∑q∈weightBox (n+2),F q)=v:=by
  obtain ⟨T,H,rfl⟩:=(physical_mem_iff _ _).mp V
  let F:(Fin 4→ℤ)→HT:=fun q=>tensorRep (tensorProject q T)
  refine ⟨F,fun q Q=>original_project_Haar_character H q Q,?_⟩
  change (∑q∈weightBox (n+2),tensorRep (tensorProject q T))=tensorRep T
  rw [←map_sum]
  exact congrArg tensorRep (actual_tensor_full_projection_sum n (⟨T,H.1,H.2.1⟩:SH n))

theorem actual_physical_cartan_span (n:ℕ):
    (⨆q:Fin 4→ℤ,physicalContinuous n q)=physical n:=by
  apply le_antisymm
  · apply iSup_le
    intro q
    exact inf_le_left
  · intro v V
    obtain ⟨F,H,E⟩:=actual_Haar_projection_sum V
    rw [←E]
    apply Submodule.sum_mem
    intro q Q
    exact (le_iSup (fun q=>physicalContinuous n q) q) (H q Q)

theorem actual_weak_TT_Cartan_complete:
    (⨆n:ℕ,⨆q:Fin 4→ℤ,physicalContinuous (n+2) q).topologicalClosure=weakTT:=by
  simp_rw [actual_physical_cartan_span]
  exact physical_complete

end D4FluxActualTensorCartanFullSpan
#print axioms AdS4CFT3.D4FluxActualTensorCartanFullSpan.actual_weak_TT_Cartan_complete
