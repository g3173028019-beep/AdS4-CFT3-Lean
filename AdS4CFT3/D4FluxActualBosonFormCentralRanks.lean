import AdS4CFT3.D4FluxActualBosonAngularRankJoin
import AdS4CFT3.D4FluxActualFormCentralDeckParity
import AdS4CFT3.D4FluxActualBosonLensAngularRankJoin

/-! # Exact trivial and central deck projection of actual scalar/exterior angular ranks

Every ordinary actual scalar and positive coexact exterior
angular layer is a genuine injective Haar restriction of its
homogeneous polynomial source. For k=1 its whole source
survives. At k=2 a branch survives in full or vanishes
according to the actual polynomial-plus-exterior parity of
its source. This proves the actual angular k=1,2 projection
for the scalar and all vector/three-form physical branches,
not just for fixed low levels.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualBosonFormCentralRanks
open D4FluxAmbientFormOscillator (Axis euler degree)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxAmbientHarmonicFormSpaces (harmonic harmonic_mem)
open D4FluxAmbientTangentialHarmonicFormLift (closed_mem)
open D4FluxActualClosedMiddleFormSplit (signed signed_mem)
open D4FluxActualFormCentralDeckParity (deck_center)
open D4FluxActualScalarLensRanks (source scalarLensEquiv)
open D4FluxActualCoexactFormLayers (Source sourceRep coexactLayer sourceRep_injective)
open D4FluxActualCoexactLensLayers (sourceDeck deckRep deckRep_injective quotientLayer)
open D4FluxActualSignedChargeDecomposition (deckLayer)
open D4FluxActualDeckSignedRank (angularRep angular_injective lensAngularLayer)
open D4FluxActualHaarCompleteCurlSpectrum (signedLayer all_signed_rank)
open D4FluxActualTensorHarmonicCoordinates (scalarEquiv)
open D4FluxActualHaarHarmonicOrthogonality (layer)
open D4FluxActualFiniteChargeSubspaceDecomposition (deck)
set_option backward.isDefEq.respectTransparency false

theorem scalar_central (n:ℕ) {k:ℕ} (hk:0<k) (hK:k≤2) (m:ℤ):
    Module.finrank ℂ (D4FluxActualScalarWeakLensTower.lens n k m)=
      if (k:ℤ)∣(n:ℤ)-m then Module.finrank ℂ (layer 0 n) else 0:=by
  rw [←(scalarLensEquiv n k m).finrank_eq,source,
    deck_center (harmonic actual (n:ℂ) 0) hk hK n 0 m (fun T h=>by
      have E:=(harmonic_mem actual _ _ _).mp h
      exact ⟨E.1.1,by simpa using E.1.2⟩)]
  change Module.finrank ℂ ↥(if (k:ℤ)∣(n:ℤ)-m then harmonic actual (n:ℂ) 0 else ⊥)=_
  by_cases Q:(k:ℤ)∣(n:ℤ)-m
  · rw [if_pos Q,if_pos Q,←(D4FluxActualBosonAngularRankJoin.scalarEquiv n).finrank_eq,(scalarEquiv n).finrank_eq]
  · rw [if_neg Q,if_neg Q,finrank_bot]
theorem coexact_central (n p:ℕ) {k:ℕ} (hk:0<k) (hK:k≤2) (m:ℤ):
    Module.finrank ℂ (quotientLayer n p k m)=
      if (k:ℤ)∣(n:ℤ)+p+1-m then Module.finrank ℂ (coexactLayer n p) else 0:=by
  rw [quotientLayer,LinearMap.finrank_range_of_inj (deckRep_injective n p k m),sourceDeck,
    deck_center (Source n p) hk hK n (p+1) m (fun T h=>
      let E:=(closed_mem actual _ _ _).mp h
      ⟨E.1.1.1,by simpa only [Nat.cast_add,Nat.cast_one] using E.1.1.2⟩)]
  change Module.finrank ℂ ↥(if (k:ℤ)∣(n:ℤ)+p+1-m then Source n p else ⊥)=_
  by_cases Q:(k:ℤ)∣(n:ℤ)+p+1-m
  · rw [if_pos Q,if_pos Q,coexactLayer,LinearMap.finrank_range_of_inj (sourceRep_injective n p)]
  · rw [if_neg Q,if_neg Q,finrank_bot]
theorem signed_central (n:ℕ) (h:Bool) {k:ℕ} (hk:0<k) (hK:k≤2) (m:ℤ):
    Module.finrank ℂ (lensAngularLayer n k h m)=
      if (k:ℤ)∣(n:ℤ)+4-m then Module.finrank ℂ (signedLayer n h) else 0:=by
  rw [lensAngularLayer,LinearMap.finrank_range_of_inj (angular_injective n k h m)]
  change Module.finrank ℂ (deck (signed n h) k m)=_
  rw [deck_center (signed n h) hk hK n 4 m (fun T hT=>
    let E:=(closed_mem actual _ _ _).mp ((signed_mem _ _ _).mp hT).1
    ⟨E.1.1.1,by norm_num;exact E.1.1.2⟩)]
  change Module.finrank ℂ ↥(if (k:ℤ)∣(n:ℤ)+4-m then signed n h else ⊥)=_
  by_cases Q:(k:ℤ)∣(n:ℤ)+4-m
  · rw [if_pos Q,if_pos Q,all_signed_rank]
  · rw [if_neg Q,if_neg Q,finrank_bot]
end D4FluxActualBosonFormCentralRanks
#print axioms AdS4CFT3.D4FluxActualBosonFormCentralRanks.signed_central
