import AdS4CFT3.D4FluxActualTensorChargedCoordinates
import AdS4CFT3.D4FluxActualTensorHaarLensSpectrum

/-! # Exact genuine physical TT lens rank from shifted scalar shell counts

The already established ordinary Haar restriction equivalence
intertwines the actual polynomial Hopf action and actual bounded
Haar pullback. It therefore identifies their twisted finite
spectral layers. The physical residue multiplicity is given by
the rank-nullity exact sequence and the true null-coordinate
products. Its scalar entries are computed by the grade-zero
charged harmonic Fischer dimension, not by a spin-two character
assumption. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorPhysicalLensRank
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualTensorRankMaps
open D4FluxActualTensorCompleteRank
open D4FluxActualTensorChargedRankSequence
open D4FluxActualTensorChargedCoordinates
open D4FluxActualTensorHaarHopfAction
open D4FluxActualTensorHaarLensSpectrum
open D4FluxActualTensorExactReynolds
open D4FluxActualTensorHaarHarmonicLayers (tensorRep)
open D4FluxActualWeakTensorTTCompleteness (physical)
open D4FluxActualOrderedPairLinearAlgebra (Upper)
open D4FluxActualNullCoframeTransform (weight)
open D4FluxActualFormCircleCharacter (angle phase)
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 3000
set_option maxHeartbeats 400000

theorem physicalEquiv_turn (n:ℕ) (t:ℝ) (T:TTKer n):
    (physicalEquiv n ((ttAction n).turn t T)).1=hTurn t (physicalEquiv n T).1:=by
  change tensorRep (D4FluxActualTensorHighestHopfCharacter.tensorTurn t (SDField n T.1))=
    hTurn t (tensorRep (SDField n T.1))
  rw [hTurn_repr]
theorem physicalEquiv_deck (n k:ℕ) (m:ℤ) (T:TTKer n):
    T∈fixed (ttAction n) k m↔(physicalEquiv n T).1∈lens (n+2) k m:=by
  rw [fixed_character]
  constructor
  · intro h
    refine ⟨(physicalEquiv n T).2, (fixed_character _ _ _ _).mpr ?_⟩
    change hTurn (angle k) (physicalEquiv n T).1=phase m (angle k) • (physicalEquiv n T).1
    rw [←physicalEquiv_turn,h,LinearEquiv.map_smul] <;> rfl
  · intro h
    apply (physicalEquiv n).injective
    apply Subtype.ext
    rw [physicalEquiv_turn,LinearEquiv.map_smul]
    exact (fixed_character _ _ _ _).mp h.2
def lensPhysicalEquiv (n k:ℕ) (m:ℤ):
    fixed (ttAction n) k m≃ₗ[ℂ]lens (n+2) k m where
  toFun T:=⟨(physicalEquiv n T.1).1,(physicalEquiv_deck n k m T.1).mp T.2⟩
  invFun v:=⟨(physicalEquiv n).symm ⟨v.1,v.2.1⟩,(physicalEquiv_deck n k m _).mpr
    (by simp only [LinearEquiv.apply_symm_apply];exact v.2)⟩
  left_inv T:=Subtype.ext ((physicalEquiv n).symm_apply_apply T.1)
  right_inv v:=Subtype.ext (congrArg (fun x:physical (n+2)=>x.1)
    ((physicalEquiv n).apply_symm_apply ⟨v.1,v.2.1⟩))
  map_add' T U:=Subtype.ext (congrArg (fun x:physical (n+2)=>x.1)
    ((physicalEquiv n).toLinearMap.map_add T.1 U.1))
  map_smul' a T:=Subtype.ext (congrArg (fun x:physical (n+2)=>x.1)
    (LinearEquiv.map_smul (physicalEquiv n) a T.1))

local instance :Fintype (Upper Axis):=inferInstanceAs (Fintype {p:Axis×Axis//p.1≤p.2})
theorem exact_lens_rank (n:ℕ) {k:ℕ} (hk:0<k) (m:ℤ):
    Module.finrank ℂ (lens (n+2) k m)+(∑i:Axis,hs (n+1) k (m-weight i))+
      (∑i:Axis,hs (n+3) k (m-weight i))=
      ∑p:Upper Axis,hs (n+2) k (m-(weight p.1.1+weight p.1.2)):=by
  have G:=quotient_kernel_count n hk m
  rw [htt,(lensPhysicalEquiv n k m).finrank_eq,vector_fixed_rank,vector_fixed_rank,symmetric_fixed_rank] at G
  exact G
end D4FluxActualTensorPhysicalLensRank
#print axioms AdS4CFT3.D4FluxActualTensorPhysicalLensRank.exact_lens_rank
