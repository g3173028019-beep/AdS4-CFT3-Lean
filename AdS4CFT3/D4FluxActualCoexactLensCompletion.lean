import AdS4CFT3.D4FluxActualCoexactLensLayers
import AdS4CFT3.D4FluxActualHaarLensCurlSpectrum
import AdS4CFT3.D4FluxActualWeakHodgeLaplaceSpectrum

/-! # Complete actual weak physical coexact p-form lens-space spectrum

Every true coexact angular polynomial layer is preserved by the
actual simultaneous Hopf geometric pullback. Its genuine cyclic
deck part is precisely the invariant/twisted eigenspace of that
bounded Haar action, proved by the injective radial source map.
The finite geometric Reynolds average maps the genuine round
complete physical span onto the true equivariant weak subspace.
All actual finite angular lens layers are mutually orthogonal.
Relative weak Laplace spectral exhaustion then gives the entire
twisted positive coexact p-form spectrum, one- and two-forms included,
with the exact actual charged joint-kernel residue multiplicities. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualCoexactLensCompletion
set_option backward.isDefEq.respectTransparency false
open D4FluxAmbientFormOscillator (degree radial)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxAmbientTangentialHarmonicFormLift (tangent_mem)
open D4FluxActualFormHopfGenerator (hopf_radial)
open D4FluxActualFormCircleCharacter (circle circle_commute phase angle)
open D4FluxActualFiniteChargeSubspaceDecomposition (deck_mem)
open D4FluxActualCoexactFormLayers (Source sourceRep sourceRep_injective coexactLayer radial_source complete_coexact
  distinct_coexact_layers)
open D4FluxActualCoexactLensLayers (sourceDeck deckRep quotientLayer quotient_into_coexact quotient_rank
  circle_source)
open D4FluxActualHaarFormHilbertRestriction (H restrict)
open D4FluxActualHaarFormCircleAction (turn turn_restrict)
open D4FluxActualHaarDeckProjection (equivariant equivariant_mem equivariant_closed average average_apply
  twist_apply average_fixed average_same)
open D4FluxActualHaarWeakTangentFormSpectrum (weak tests)
open D4FluxActualWeakHodgeLaplaceSpectrum (frequency frequency_injective)
open D4FluxActualFormHomogeneousShellRank (closed_finite)
open scoped InnerProductSpace

theorem turn_source (n p:ℕ) (t:ℝ) (T:Source n p):
    turn p t (sourceRep n p T)=sourceRep n p ⟨circle t T.1,circle_source n p t T.2⟩:=by
  have hd:=((tangent_mem actual _ _ _).mp (radial_source T.2)).1.1.2
  change turn p t (restrict p (radial actual T.1))=restrict p (radial actual (circle t T.1))
  rw [turn_restrict _ _ hd,circle_commute t _ hopf_radial]
theorem turn_coexact (n p:ℕ) (t:ℝ) {v:H p} (hv:v∈coexactLayer n p):
    turn p t v∈coexactLayer n p:=by
  obtain ⟨T,rfl⟩:=hv
  rw [turn_source]
  exact ⟨_,rfl⟩
theorem source_angular_equivariance {n p k:ℕ} {m:ℤ} (T:Source n p):
    sourceRep n p T∈equivariant p k m↔T.1∈sourceDeck n p k m:=by
  rw [equivariant_mem,turn_source,←map_smul]
  constructor
  · intro E
    exact (deck_mem _ _ _ _).mpr ⟨T.2,congrArg Subtype.val (sourceRep_injective n p E)⟩
  · intro E
    exact congrArg (sourceRep n p) (Subtype.ext ((deck_mem _ _ _ _).mp E).2)
theorem lens_layer_intersection (n p k:ℕ) (m:ℤ):
    quotientLayer n p k m=coexactLayer n p⊓equivariant p k m:=by
  apply le_antisymm
  · rintro _ ⟨T,rfl⟩
    refine ⟨⟨⟨T.1,T.2.1⟩,rfl⟩,?_⟩
    exact (source_angular_equivariance (T:=⟨T.1,T.2.1⟩)).mpr T.2
  · rintro v ⟨hv,he⟩
    obtain ⟨T,rfl⟩:=hv
    exact ⟨⟨T.1,(source_angular_equivariance T).mp he⟩,rfl⟩
theorem average_coexact (n p k:ℕ) (m:ℤ) {v:H p} (hv:v∈coexactLayer n p):
    average p k m v∈coexactLayer n p:=by
  rw [average_apply]
  apply (coexactLayer n p).smul_mem
  apply Submodule.sum_mem
  intro j hj
  rw [twist_apply]
  exact (coexactLayer n p).smul_mem _ (turn_coexact n p _ hv)
theorem average_lens (n p k:ℕ) (m:ℤ) (hk:0 < k) {v:H p} (hv:v∈coexactLayer n p):
    average p k m v∈quotientLayer n p k m:=by
  rw [lens_layer_intersection]
  exact ⟨average_coexact n p k m hv,average_fixed p k m hk v⟩

def quotientWeak (p k:ℕ) (m:ℤ):Submodule ℂ (H (p+1)):=weak p⊓equivariant (p+1) k m
theorem quotientWeak_closed (p k:ℕ) (m:ℤ):IsClosed (quotientWeak p k m:Set (H (p+1))):=
  (tests p).isClosed_orthogonal.inter (equivariant_closed (p+1) k m)
theorem quotient_into_weak (n p k:ℕ) (m:ℤ):quotientLayer n (p+1) k m ≤ quotientWeak p k m:=by
  have E:coexactLayer n (p+1) ≤ weak p:=by
    rw [←complete_coexact]
    exact (le_iSup (fun n=>coexactLayer n (p+1)) n).trans (Submodule.le_topologicalClosure _)
  rw [lens_layer_intersection]
  exact inf_le_inf E le_rfl
theorem complete_lens_coexact (p k:ℕ) (m:ℤ) (hk:0 < k):
    (⨆n:ℕ,quotientLayer n (p+1) k m).topologicalClosure=quotientWeak p k m:=by
  let S:Submodule ℂ (H (p+1)):=⨆n:ℕ,coexactLayer n (p+1)
  let L:Submodule ℂ (H (p+1)):=⨆n:ℕ,quotientLayer n (p+1) k m
  change L.topologicalClosure=quotientWeak p k m
  apply le_antisymm
  · have E:L ≤ quotientWeak p k m:=iSup_le fun n=>quotient_into_weak n p k m
    exact Submodule.topologicalClosure_minimal _ E (quotientWeak_closed p k m)
  · intro v hv
    have hS:v∈S.topologicalClosure:=by
      change v∈(⨆n:ℕ,coexactLayer n (p+1)).topologicalClosure
      rw [complete_coexact]
      exact hv.1
    have mapSmall:S.map (average (p+1) k m).toLinearMap ≤ L:=by
      apply Submodule.map_le_iff_le_comap.mpr
      apply iSup_le
      intro n w hw
      exact (le_iSup (fun n=>quotientLayer n (p+1) k m) n) (average_lens n (p+1) k m hk hw)
    have E:average (p+1) k m v∈L.topologicalClosure:=
      ((S.topologicalClosure_map (average (p+1) k m)).trans (Submodule.topologicalClosure_mono mapSmall)) ⟨v,hS,rfl⟩
    rw [average_same (p+1) k m hk hv.2] at E
    exact E
theorem quotient_orthogonal {n j p k:ℕ} {m:ℤ} (hne:n≠j) {v w:H (p+1)}
    (hv:v∈quotientLayer n (p+1) k m) (hw:w∈quotientLayer j (p+1) k m):inner ℂ v w=0:=
  distinct_coexact_layers hne (quotient_into_coexact n (p+1) k m hv) (quotient_into_coexact j (p+1) k m hw)
instance quotient_source_finite (n p k:ℕ) (m:ℤ):Module.Finite ℂ (sourceDeck n p k m):=by
  letI:Module.Finite ℂ (Source n p):=closed_finite n (p+1)
  have E:sourceDeck n p k m ≤ Source n p:=inf_le_left
  exact Submodule.finiteDimensional_of_le E
instance quotient_finite (n p k:ℕ) (m:ℤ):Module.Finite ℂ (quotientLayer n p k m):=by
  change Module.Finite ℂ (LinearMap.range (deckRep n p k m))
  letI:Module.Finite ℂ (sourceDeck n p k m):=quotient_source_finite n p k m
  exact D4FluxActualWeakHodgeLaplaceSpectrum.finite_range (V:=sourceDeck n p k m) (W:=H p) (deckRep n p k m)
def weakLensEigen (p k:ℕ) (m:ℤ) (lam:ℝ) (v:H (p+1)):Prop:=
  D4FluxWeakSpectralExhaustion.weak (fun n=>quotientLayer n (p+1) k m)
    (fun n=>frequency n (p+1)) lam v
theorem lens_spectrum_test (n p k:ℕ) (m:ℤ) {v:H (p+1)} (hv:v∈quotientLayer n (p+1) k m):
    weakLensEigen p k m (frequency n (p+1)) v:=by
  intro j w hw
  by_cases H:j=n
  · subst j;simp
  · rw [quotient_orthogonal H hw hv,mul_zero]
theorem weak_lens_exhausted (p k:ℕ) (m:ℤ) (hk:0 < k) (lam:ℝ) (v:H (p+1))
    (hv:v∈quotientWeak p k m) (h:weakLensEigen p k m lam v) (hn:v≠0):
      ∃n:ℕ,lam=frequency n (p+1)∧v∈quotientLayer n (p+1) k m:=
  D4FluxRelativeWeakSpectralExhaustion.exhausted
      (fun n=>quotientLayer n (p+1) k m) (fun n=>frequency n (p+1))
        (quotientWeak p k m) (complete_lens_coexact p k m hk) (frequency_injective _)
      (fun i v hv=>lens_spectrum_test i p k m hv) lam v hv h hn
end D4FluxActualCoexactLensCompletion
#print axioms AdS4CFT3.D4FluxActualCoexactLensCompletion.complete_lens_coexact
#print axioms AdS4CFT3.D4FluxActualCoexactLensCompletion.weak_lens_exhausted
