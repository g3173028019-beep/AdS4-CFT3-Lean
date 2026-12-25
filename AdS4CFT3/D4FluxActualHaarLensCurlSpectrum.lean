import AdS4CFT3.D4FluxActualHaarDeckProjection
import AdS4CFT3.D4FluxActualDeckSignedRank

/-! # Complete actual weak L² lens-space signed internal curl spectrum

A tensor field on the lens quotient is represented by the
ordinary invariant (or a twisted-character equivariant) tensor
field on the round covering sphere. The bounded geometric
Reynolds projection transfers the complete actual unquotiented
physical weak span to exactly the quotient equivariant weak
space. Every finite signed spherical layer is preserved;
its projected image is precisely the actual signed deck layer
rather than a guessed count of SU(4) multiplets. Orthogonality
is inherited from the genuine round Haar pairing. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualHaarLensCurlSpectrum
open D4FluxAmbientFormOscillator (euler degree exterior codiff radial)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxActualAmbientHodgeStar (hodge)
open D4FluxAmbientTangentialHarmonicFormLift (closed_mem tangent_mem)
open D4FluxActualClosedMiddleFormSplit (signed signed_mem middle)
open D4FluxActualFormHopfGenerator (hopf_d hopf_c hopf_euler hopf_degree hopf_radial charge_hodge)
open D4FluxActualFormCircleCharacter (circle circle_commute circle_charged phase angle circle_basis)
open D4FluxActualNullCoframeTransform (nullTensorBasis)
open D4FluxActualNullFormBasisCharge (tensorWeight null_basis_charge)
open D4FluxActualSignedChargeDecomposition (grade_support basis_expansion signedCharge deckLayer deck_mem)
open D4FluxActualNullFormGradedShell (null_degree_basis)
open D4FluxActualTangentThreeCurlConverse (radial_tangent)
open D4FluxActualHaarFormHilbertRestriction (H restrict)
open D4FluxActualHaarCompleteCurlSpectrum (signedRep signedLayer signed_injective complete_signed
  opposite_in_same_layer different_signed_layers)
open D4FluxActualHaarWeakTangentFormSpectrum (weak tests)
open D4FluxActualHaarFormCircleAction (turn turn_restrict)
open D4FluxActualHaarDeckProjection (equivariant equivariant_mem equivariant_closed average average_apply
  twist_apply average_fixed average_same)
open D4FluxActualDeckSignedRank (angularRep lensAngularLayer deck_into_signed lensAngular_rank)
open scoped InnerProductSpace

theorem circle_hodge (t:ℝ) {T:Form} (hd:degree actual T=(4:ℂ) • T):
    circle t (hodge T)=hodge (circle t T):=by
  rw [←basis_expansion T]
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro i hi
  have E:i.2.card=4:=grade_support hd (Finsupp.mem_support_iff.mp hi)
  have R:=charge_hodge (null_basis_charge i.1 i.2) (by rw [null_degree_basis,E];norm_num)
  rw [circle_charged t R,circle_basis,map_smul]
theorem circle_signed (n:ℕ) (h:Bool) (t:ℝ) {T:Form} (hT:T∈signed n h):
    circle t T∈signed n h:=by
  have E:=(signed_mem _ _ _).mp hT
  have C:=(closed_mem actual _ _ _).mp E.1
  apply (signed_mem _ _ _).mpr
  refine ⟨(closed_mem actual _ _ _).mpr ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · rw [←circle_commute t _ hopf_euler,C.1.1.1,map_smul]
  · rw [←circle_commute t _ hopf_degree,C.1.1.2,map_smul]
  · rw [←circle_commute t _ hopf_d,C.1.2,map_zero]
  · rw [←circle_commute t _ hopf_c,C.2,map_zero]
  · rw [←circle_hodge t C.1.1.2,E.2,map_smul]
theorem turn_signedRep (n:ℕ) (h:Bool) (t:ℝ) (T:signed n h):
    turn 3 t (signedRep n h T)=signedRep n h ⟨circle t T.1,circle_signed n h t T.2⟩:=by
  have hd:=((tangent_mem actual _ _ _).mp (radial_tangent ((signed_mem _ _ _).mp T.2).1)).1.1.2
  change turn 3 t (restrict 3 (radial actual T.1))=restrict 3 (radial actual (circle t T.1))
  rw [turn_restrict _ _ hd,circle_commute t _ hopf_radial]
theorem turn_signed_layer (n:ℕ) (h:Bool) (t:ℝ) {v:H 3} (hv:v∈signedLayer n h):
    turn 3 t v∈signedLayer n h:=by
  obtain ⟨T,rfl⟩:=hv
  rw [turn_signedRep]
  exact ⟨_,rfl⟩
theorem signed_angular_deck {n k:ℕ} {h:Bool} {m:ℤ} (T:signed n h):
    signedRep n h T∈equivariant 3 k m↔T.1∈deckLayer n h k m:=by
  rw [equivariant_mem,turn_signedRep,←map_smul]
  constructor
  · intro E
    exact (deck_mem _ _ _ _ _).mpr ⟨T.2,congrArg Subtype.val (signed_injective n h E)⟩
  · intro E
    exact congrArg (signedRep n h) (Subtype.ext ((deck_mem _ _ _ _ _).mp E).2)
theorem lens_exact_intersection (n k:ℕ) (h:Bool) (m:ℤ):
    lensAngularLayer n k h m=signedLayer n h⊓equivariant 3 k m:=by
  apply le_antisymm
  · rintro _ ⟨T,rfl⟩
    refine ⟨⟨⟨T.1,T.2.1⟩,rfl⟩,?_⟩
    exact (signed_angular_deck (T:=⟨T.1,T.2.1⟩)).mpr T.2
  · rintro v ⟨hv,he⟩
    obtain ⟨T,rfl⟩:=hv
    exact ⟨⟨T.1,(signed_angular_deck T).mp he⟩,rfl⟩
theorem average_signed (n k:ℕ) (h:Bool) (m:ℤ) {v:H 3} (hv:v∈signedLayer n h):
    average 3 k m v∈signedLayer n h:=by
  rw [average_apply]
  apply (signedLayer n h).smul_mem
  apply Submodule.sum_mem
  intro j hj
  rw [twist_apply]
  exact (signedLayer n h).smul_mem _ (turn_signed_layer n h _ hv)
theorem average_lens (n k:ℕ) (h:Bool) (m:ℤ) (hk:0 < k) {v:H 3} (hv:v∈signedLayer n h):
    average 3 k m v∈lensAngularLayer n k h m:=by
  rw [lens_exact_intersection]
  exact ⟨average_signed n k h m hv,average_fixed 3 k m hk v⟩
def lensWeak (k:ℕ) (m:ℤ):Submodule ℂ (H 3):=weak 2⊓equivariant 3 k m
theorem lensWeak_closed (k:ℕ) (m:ℤ):IsClosed (lensWeak k m:Set (H 3)):=by
  exact (tests 2).isClosed_orthogonal.inter (equivariant_closed 3 k m)
theorem lens_layer_weak (n k:ℕ) (h:Bool) (m:ℤ):lensAngularLayer n k h m ≤ lensWeak k m:=by
  have E:signedLayer n h ≤ weak 2:=by
    rw [←complete_signed]
    exact ((le_iSup (signedLayer n) h).trans (le_iSup (fun n=>⨆h:Bool,signedLayer n h) n)).trans
      (Submodule.le_topologicalClosure _)
  rw [lens_exact_intersection]
  exact inf_le_inf E le_rfl
theorem complete_lens (k:ℕ) (m:ℤ) (hk:0 < k):
    (⨆n:ℕ,⨆h:Bool,lensAngularLayer n k h m).topologicalClosure=lensWeak k m:=by
  let S:Submodule ℂ (H 3):=⨆n:ℕ,⨆h:Bool,signedLayer n h
  let L:Submodule ℂ (H 3):=⨆n:ℕ,⨆h:Bool,lensAngularLayer n k h m
  change L.topologicalClosure=lensWeak k m
  apply le_antisymm
  · have E:L ≤ lensWeak k m:=iSup_le fun n=>iSup_le fun h=>lens_layer_weak n k h m
    exact Submodule.topologicalClosure_minimal _ E (lensWeak_closed k m)
  · intro v hv
    have hS:v∈S.topologicalClosure:=by
      change v∈(⨆n:ℕ,⨆h:Bool,signedLayer n h).topologicalClosure
      rw [complete_signed]
      exact hv.1
    have mapSmall:S.map (average 3 k m).toLinearMap ≤ L:=by
      apply Submodule.map_le_iff_le_comap.mpr
      apply iSup_le;intro n
      apply iSup_le;intro h w hw
      have E:average 3 k m w∈lensAngularLayer n k h m:=average_lens n k h m hk hw
      exact ((le_iSup (lensAngularLayer n k · m) h).trans
        (le_iSup (fun n=>⨆h:Bool,lensAngularLayer n k h m) n)) E
    have E:average 3 k m v∈L.topologicalClosure:=
      ((S.topologicalClosure_map (average 3 k m)).trans (Submodule.topologicalClosure_mono mapSmall)) ⟨v,hS,rfl⟩
    rw [average_same 3 k m hk hv.2] at E
    exact E
theorem opposite_lens (n k:ℕ) (m:ℤ) {v w:H 3}
    (hv:v∈lensAngularLayer n k false m) (hw:w∈lensAngularLayer n k true m):inner ℂ v w=0:=
  opposite_in_same_layer n (deck_into_signed n k false m hv) (deck_into_signed n k true m hw)
theorem different_lens {n r k:ℕ} {h j:Bool} {m:ℤ} (hne:n≠r) {v w:H 3}
    (hv:v∈lensAngularLayer n k h m) (hw:w∈lensAngularLayer r k j m):inner ℂ v w=0:=
  different_signed_layers hne (deck_into_signed n k h m hv) (deck_into_signed r k j m hw)
end D4FluxActualHaarLensCurlSpectrum
#print axioms AdS4CFT3.D4FluxActualHaarLensCurlSpectrum.lens_exact_intersection
#print axioms AdS4CFT3.D4FluxActualHaarLensCurlSpectrum.complete_lens
