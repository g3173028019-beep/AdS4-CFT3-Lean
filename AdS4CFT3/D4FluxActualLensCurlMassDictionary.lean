import AdS4CFT3.D4FluxActualHaarLensCurlSpectrum
import AdS4CFT3.D4FluxActualRoundThreeFormMassLayerComplete

/-! # Actual complete lens internal three-form KK mass and boundary weight dictionary

The true finite equivariant angular layers now have a complete
weak Hilbert span. Applying the standard local Freund–Rubin
linearized mass polynomial (curl²+6 curl)/4 to the genuine
polynomial representatives gives the exact light/heavy masses
with the same deck-residue multiplicities. The standard
AdS₄ scalar equation Δ(Δ−3)=m²L² yields respective standard
boundary weights (n+4)/2 and (n+10)/2. The branch choice is
explicit; this does not assert alternate quantization is
excluded by the scalar mass equation alone, nor does it assert
nonperturbative interacting CFT operator completeness. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualLensCurlMassDictionary
open D4FluxAmbientFormOscillator (radial)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxActualClosedMiddleFormSplit (signed)
open D4FluxActualTangentThreeCurlConverse (radial_signed curlPoly curlEigenspace curl_eigen_mem weight)
open D4FluxActualRoundThreeFormMassLayerComplete (massOp mass signed_mass)
open D4FluxActualSignedChargeDecomposition (deckLayer deck_mem residues signedCharge)
open D4FluxActualDeckSignedRank (angularRep lensAngularLayer lensAngular_rank angular_injective)
open D4FluxActualHaarFormHilbertRestriction (H restrict)
open D4FluxActualHaarLensCurlSpectrum (lensWeak complete_lens)

def standardDelta (n:ℕ) (h:Bool):ℂ:=
  if h then ((n:ℂ)+10)/2 else ((n:ℂ)+4)/2
theorem boundary_mass (n:ℕ) (h:Bool):
    standardDelta n h*(standardDelta n h-3)=mass n h:=by
  cases h <;>simp [standardDelta,mass] <;>ring
theorem standard_branch (n:ℕ) (h:Bool):(3/2:ℝ)≤(standardDelta n h).re:=by
  cases h <;>simp [standardDelta,Complex.div_re,Complex.normSq_apply] <;>linarith [Nat.cast_nonneg (α:=ℝ) n]
theorem exact_mass_for_deck (n k:ℕ) (h:Bool) (m:ℤ) (T:deckLayer n h k m):
    massOp (radial actual T.1)=mass n h • radial actual T.1:=
  signed_mass (radial_signed T.2.1)
theorem actual_angular_mass (n k:ℕ) (h:Bool) (m:ℤ) (T:deckLayer n h k m):
    restrict 3 (massOp (radial actual T.1))=mass n h • angularRep n k h m T:=by
  rw [exact_mass_for_deck,map_smul]
  rfl
theorem every_lens_layer_mass (n k:ℕ) (h:Bool) (m:ℤ) {v:H 3}
    (hv:v∈lensAngularLayer n k h m):
    ∃T:deckLayer n h k m,angularRep n k h m T=v∧
      restrict 3 (massOp (radial actual T.1))=
        (standardDelta n h*(standardDelta n h-3)) • v:=by
  obtain ⟨T,rfl⟩:=hv
  refine ⟨T,rfl,?_⟩
  rw [boundary_mass]
  exact actual_angular_mass n k h m T
/-- Completeness in the genuine weak angular sector and the exact
finite mass multiplicities, including the standard AdS branch. -/
theorem physical_spectrum (k:ℕ) (m:ℤ) (hk:0 < k):
    (⨆n:ℕ,⨆h:Bool,lensAngularLayer n k h m).topologicalClosure=lensWeak k m∧
    ∀n h,Module.finrank ℂ (lensAngularLayer n k h m)=
      (∑q∈residues n k m,Module.finrank ℂ (signedCharge n h q))∧
      standardDelta n h*(standardDelta n h-3)=mass n h:=by
  refine ⟨complete_lens k m hk,?_⟩
  intro n h
  exact ⟨lensAngular_rank n k h m hk,boundary_mass n h⟩
end D4FluxActualLensCurlMassDictionary
#print axioms AdS4CFT3.D4FluxActualLensCurlMassDictionary.every_lens_layer_mass
#print axioms AdS4CFT3.D4FluxActualLensCurlMassDictionary.physical_spectrum
