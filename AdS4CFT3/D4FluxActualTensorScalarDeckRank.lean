import AdS4CFT3.D4FluxActualTensorChargedRankSequence
import AdS4CFT3.D4FluxActualFiniteChargeSubspaceDecomposition
import AdS4CFT3.D4FluxActualScalarLensRanks

/-! # Scalar coefficient deck rank from the actual charged harmonic shell

The scalar deck sectors that occur in the tensor exact sequence
are not unspecified multiplicities: each is linearly isomorphic
to the grade-zero exterior harmonic deck sector. The checked
finite charge decomposition and Fischer/Laplacian rank give
their precise finite sum of charged polynomial shell differences.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorScalarDeckRank
open D4FluxAmbientFormOscillator (Axis degree)
open D4FluxActualAmbientExteriorForms (P Form actual)
open D4FluxActualTensorPolynomialTT (scalarEmbed)
open D4FluxActualTensorVectorHarmonic
open D4FluxActualTensorHarmonicCoordinates
open D4FluxActualTensorHopfGroup (scalar_circle)
open D4FluxActualFormHopfPullback (polyRotate)
open D4FluxActualTensorExactReynolds
open D4FluxActualTensorChargedRankSequence
open D4FluxActualFormCircleCharacter (circle angle phase)
open D4FluxAmbientHarmonicFormSpaces (harmonic harmonic_mem)
open D4FluxActualFormChargeProjection (project project_euler project_degree project_lap)
open D4FluxActualChargedHarmonicRank (harmon harmonic_charge_rank)
open D4FluxActualFiniteChargeSubspaceDecomposition (deck deck_mem supported residues exact_deck_rank)
open D4FluxActualSignedChargeDecomposition (grade_support euler_support tensor_bound)
open D4FluxActualNullFormGradedShell (ShellLabel)
open D4FluxActualFormHarmonicRank (harmonic_finite)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

open D4FluxActualScalarLensRanks (scalarWindow source source_rank)
theorem scalar_deck_character (n k:ℕ) (m:ℤ) (f:H n):
    f∈fixed (scalarAction n) k m↔(scalarEquiv n f).1∈deck (harmonic actual (n:ℂ) 0) k m:=by
  rw [fixed_character,deck_mem]
  refine ⟨?_,?_⟩
  · intro h
    refine ⟨f.2,?_⟩
    have E:=congrArg Subtype.val h
    change polyRotate (angle k) f.1=phase m (angle k) • f.1 at E
    change circle (angle k) (scalarEmbed f.1)=phase m (angle k) • scalarEmbed f.1
    rw [scalar_circle,E,map_smul scalarEmbed]
  · intro h
    apply Subtype.ext
    have E:=h.2
    change circle (angle k) (scalarEmbed f.1)=phase m (angle k) • scalarEmbed f.1 at E
    rw [scalar_circle,←map_smul scalarEmbed] at E
    exact D4FluxActualTensorPolynomialTT.scalarEmbed_inj E
def scalarDeckEquiv (n k:ℕ) (m:ℤ):
    fixed (scalarAction n) k m≃ₗ[ℂ]deck (harmonic actual (n:ℂ) 0) k m where
  toFun f:=⟨(scalarEquiv n f.1).1,(scalar_deck_character n k m f.1).mp f.2⟩
  invFun T:=⟨(scalarEquiv n).symm ⟨T.1,T.2.1⟩,(scalar_deck_character n k m _).mpr (by simp only [LinearEquiv.apply_symm_apply];exact T.2)⟩
  left_inv f:=Subtype.ext ((scalarEquiv n).symm_apply_apply f.1)
  right_inv T:=Subtype.ext (congrArg (fun x:harmonic actual (n:ℂ) 0=>x.1)
    ((scalarEquiv n).apply_symm_apply ⟨T.1,T.2.1⟩))
  map_add' f g:=Subtype.ext (congrArg (fun x:harmonic actual (n:ℂ) 0=>x.1)
    ((scalarEquiv n).toLinearMap.map_add f.1 g.1))
  map_smul' a f:=Subtype.ext (congrArg (fun x:harmonic actual (n:ℂ) 0=>x.1)
    (LinearEquiv.map_smul (scalarEquiv n) a f.1))

theorem exact_scalar_residue_rank (n:ℕ) {k:ℕ} (hk:0<k) (m:ℤ):
    hs n k m=∑q∈residues (scalarWindow n) k m,
      (Fintype.card (ShellLabel n 0 q)-if n<2 then 0 else Fintype.card (ShellLabel (n-2) 0 q)):=by
  rw [hs,(scalarDeckEquiv n k m).finrank_eq]
  exact source_rank n hk m
end D4FluxActualTensorScalarDeckRank
#print axioms AdS4CFT3.D4FluxActualTensorScalarDeckRank.exact_scalar_residue_rank
