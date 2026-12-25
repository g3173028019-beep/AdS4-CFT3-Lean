import AdS4CFT3.D4FluxActualTensorCartanLagrangeHaarSpan
import AdS4CFT3.D4FluxActualTensorCartanLensHaarRank

/-! # Complete true continuous Cartan refinement on the genuine TT lens quotient

The original continuous Cartan decomposition can be retained
on the actual twisted lens sector by applying the established
bounded cyclic Haar average to each original component. Each
component transforms by its genuine total Hopf character, so
the average stays in its actual continuous Cartan submodule.
The exact original lens fixed-point identity reconstructs
the original field after averaging. This proves weak Hilbert
completeness on every actual twisted lens sector.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanLagrangeLensSpan
open D4FluxActualTensorCartanLagrangeHaarSpan (original_Haar_lagrange_sum)
open D4FluxActualTensorCartanLensHaarRank (cartanLens original_Haar_full_Hopf actual_cartan_lens_all_or_zero)
open D4FluxActualTensorCartanPhysicalContinuousRank (physicalContinuous physical_continuous_mem)
open D4FluxActualTensorHaarHarmonicLayers (HT)
open D4FluxActualTensorHaarHopfAction (hTurn)
open D4FluxActualTensorHaarLensSpectrum (lens lensWeak lens_complete hCircle avgCL avgCL_eq avg_lens)
open D4FluxActualTensorExactReynolds (avg_apply twist_apply avg_same)
open D4FluxActualCartanScalarResidueWindow (weightBox)
open D4FluxActualFormCircleCharacter (phase angle)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 110000

theorem original_avg_cartan (n k:ℕ) (m:ℤ) (q:Fin 4→ℤ) {v:HT} (V:v∈physicalContinuous n q):
    avgCL k m v∈physicalContinuous n q:=by
  rw [avgCL_eq,avg_apply]
  apply (physicalContinuous n q).smul_mem
  apply Submodule.sum_mem
  intro j J
  rw [twist_apply]
  change phase (-m) ((j:ℝ)*angle k) • hTurn ((j:ℝ)*angle k) v∈physicalContinuous n q
  rw [original_Haar_full_Hopf V]
  exact (physicalContinuous n q).smul_mem _ ((physicalContinuous n q).smul_mem _ V)

theorem actual_lens_cartan_component (n k:ℕ) (hk:0<k) (m:ℤ) (q:Fin 4→ℤ)
    {v:HT} (V:v∈physicalContinuous n q):avgCL k m v∈cartanLens n k m q:=
  ⟨original_avg_cartan n k m q V,avg_lens n k m hk ((physical_continuous_mem _ _ _).mp V).1⟩

theorem actual_lens_Haar_cartan_sum (n k:ℕ) (hk:0<k) (m:ℤ) {v:HT} (V:v∈lens (n+2) k m):
    ∃F:(Fin 4→ℤ)→HT,(∀q∈weightBox (n+4),F q∈cartanLens (n+2) k m q)∧
      (∑q∈weightBox (n+4),F q)=v:=by
  obtain ⟨F,H,E⟩:=original_Haar_lagrange_sum V.1
  refine ⟨fun q=>avgCL k m (F q),fun q Q=>actual_lens_cartan_component (n+2) k hk m q (H q Q),?_⟩
  rw [←map_sum,E,avgCL_eq,avg_same hCircle hk V.2]

theorem actual_lens_cartan_span (n k:ℕ) (hk:0<k) (m:ℤ):
    (⨆q:Fin 4→ℤ,cartanLens (n+2) k m q)=lens (n+2) k m:=by
  apply le_antisymm
  · exact iSup_le (fun q=>inf_le_right)
  · intro v V
    obtain ⟨F,H,E⟩:=actual_lens_Haar_cartan_sum n k hk m V
    rw [←E]
    apply Submodule.sum_mem
    intro q Q
    exact (le_iSup (fun q=>cartanLens (n+2) k m q) q) (H q Q)

theorem actual_weak_TT_lens_Cartan_complete (k:ℕ) (hk:0<k) (m:ℤ):
    (⨆n:ℕ,⨆q:Fin 4→ℤ,cartanLens (n+2) k m q).topologicalClosure=lensWeak k m:=by
  simp_rw [actual_lens_cartan_span _ k hk m]
  exact lens_complete k m hk

end D4FluxActualTensorCartanLagrangeLensSpan
#print axioms AdS4CFT3.D4FluxActualTensorCartanLagrangeLensSpan.actual_weak_TT_lens_Cartan_complete
