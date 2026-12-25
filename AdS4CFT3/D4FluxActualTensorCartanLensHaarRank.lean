import AdS4CFT3.D4FluxActualTensorCartanPhysicalContinuousRank
import AdS4CFT3.D4FluxActualTensorCartanHopfSelection
import AdS4CFT3.D4FluxActualTensorWeakMassSpectrum

/-! # Actual individual full-Cartan physical TT lens sector and mass

The actual physical TT Haar four-character layer carries
the original continuous Hopf charge equal to the sum of
its integer four-weights. Its intersection with the actual
twisted lens eigenspace is therefore either the entire class
or zero. The actual original TT mass eigenvalue and AdS
boundary weight are unchanged by this genuine geometric
restriction. The rank is the already checked explicit
continuous four-weight multiplicity, not a charge-label map.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanLensHaarRank
open D4FluxActualTensorCartanPhysicalContinuousRank (physicalContinuous physical_continuous_mem polynomial_plane_of_Haar physical_continuous_rank)
open D4FluxActualTensorCartanHopfSelection (tensor_total_Hopf_character)
open D4FluxActualTensorCartanStableMultiplicity (stableMultiplicity)
open D4FluxActualTensorCartanCharacter (geometricTensorCartan)
open D4FluxActualTensorHaarLensSpectrum (lens hCircle weakLensEigen lens_eigen)
open D4FluxActualTensorHaarHopfAction (hTurn hTurn_repr)
open D4FluxActualTensorHaarHarmonicLayers (HT tensorRep)
open D4FluxActualWeakTensorTTCompleteness (physical physical_mem_iff)
open D4FluxActualTensorExactReynolds (fixed_character)
open D4FluxActualFormCircleCharacter (angle phase deck_phase_iff)
open D4FluxActualTensorWeakMassSpectrum (frequency weakEigen layer_eigen standard_weight)
open D4FluxActualTensorFreundRubinMass (massSq delta)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 110000

theorem original_Haar_full_Hopf {n:ℕ} {q:Fin 4→ℤ} {v:HT} (H:v∈physicalContinuous n q) (t:ℝ):
    hTurn t v=phase (∑a:Fin 4,q a) t • v:=by
  obtain ⟨P,E⟩:=(physical_continuous_mem _ _ _).mp H
  obtain ⟨T,hT,rfl⟩:=(physical_mem_iff _ _).mp P
  have G:geometricTensorCartan q T:=fun a s=>polynomial_plane_of_Haar hT.1 a s (q a) (E a s)
  rw [hTurn_repr,tensor_total_Hopf_character G,map_smul]

def cartanLens (n k:ℕ) (m:ℤ) (q:Fin 4→ℤ):Submodule ℂ HT:=
  physicalContinuous n q⊓lens n k m

theorem actual_cartan_lens_all_or_zero (n:ℕ) {k:ℕ} (hk:0<k) (m:ℤ) (q:Fin 4→ℤ):
    cartanLens n k m q=if (k:ℤ)∣(∑a:Fin 4,q a)-m then physicalContinuous n q else ⊥:=by
  classical
  by_cases D:(k:ℤ)∣(∑a:Fin 4,q a)-m
  · rw [if_pos D]
    apply le_antisymm inf_le_left
    intro v V
    refine ⟨V,((physical_continuous_mem _ _ _).mp V).1,?_⟩
    apply (fixed_character _ _ _ _).mpr
    change hTurn (angle k) v=phase m (angle k) • v
    rw [original_Haar_full_Hopf V,(deck_phase_iff hk _ _).mpr D]
  · rw [if_neg D]
    apply le_antisymm _ bot_le
    intro v V
    change v=0
    by_contra N
    have E:=original_Haar_full_Hopf V.1 (angle k)
    have F:= (fixed_character _ _ _ _).mp V.2.2
    change hTurn (angle k) v=phase m (angle k) • v at F
    exact D ((deck_phase_iff hk _ _).mp (smul_left_injective ℂ N (E.symm.trans F)))

theorem actual_cartan_lens_rank (n:ℕ) {k:ℕ} (hk:0<k) (m:ℤ) (q:Fin 4→ℤ):
    Module.finrank ℂ (cartanLens (n+2) k m q)=
      if (k:ℤ)∣(∑a:Fin 4,q a)-m then stableMultiplicity n q else 0:=by
  classical
  by_cases D:(k:ℤ)∣(∑a:Fin 4,q a)-m
  · rw [actual_cartan_lens_all_or_zero (n+2) hk,if_pos D,if_pos D]
    exact physical_continuous_rank n q
  · rw [actual_cartan_lens_all_or_zero (n+2) hk,if_neg D,if_neg D,finrank_bot]

theorem actual_cartan_lens_mass (n k:ℕ) (m:ℤ) (q:Fin 4→ℤ) {v:HT}
    (V:v∈cartanLens (n+2) k m q):
    weakEigen (frequency n) v∧weakLensEigen k m (frequency n) v∧
      delta (n+2)*(delta (n+2)-3)=frequency n:=⟨layer_eigen n V.2.1,lens_eigen n k m V.2,standard_weight n⟩

end D4FluxActualTensorCartanLensHaarRank
#print axioms AdS4CFT3.D4FluxActualTensorCartanLensHaarRank.actual_cartan_lens_rank
#print axioms AdS4CFT3.D4FluxActualTensorCartanLensHaarRank.actual_cartan_lens_mass
