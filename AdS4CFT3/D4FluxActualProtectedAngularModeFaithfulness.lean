import AdS4CFT3.D4FluxActualProtectedAngularCollectionBridge

/-! # Full allowed highest-Hopf angular labels correspond to distinct true modes

The direct physical label dictionary uses actual Haar
vectors, not only formal cardinal labels. Within a fixed
degree these vectors are the actual basis elements of the
complete pure Hopf layer and are linearly independent.
Across different degrees they are orthogonal in the genuine
Haar pairing. Therefore no two distinct allowed physical
letter labels can denote the same actual scalar vector.
The image may be used directly as the alphabet of the
finite protected collections; no interacting multi-particle
Hilbert space assertion is needed. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualProtectedAngularModeFaithfulness
open scoped InnerProductSpace
open D4FluxActualProtectedAngularLetterBridge (AngularLetter angularVector actual_highest_charge)
open D4FluxActualProtectedAngularCollectionBridge (AngularCollection)
open D4FluxActualPureHopfHaarSpan (pure_mem modeVector actualBasis independent vector_nonzero vector_orthogonal)
open D4FluxActualHaarHarmonicOrthogonality (different_degree)
open D4FluxActualHaarFormHilbertRestriction (H)
variable (k J:ℕ)
theorem actual_vector_nonzero (s:AngularLetter k J):angularVector k J s≠0:=
  vector_nonzero _ _
theorem physical_vector_orthogonal (s t:AngularLetter k J) (h:s≠t):
    inner ℂ (angularVector k J s) (angularVector k J t)=0:=by
  by_cases E:s.1=t.1
  · obtain ⟨d,e⟩:=s
    obtain ⟨c,f⟩:=t
    change d=c at E
    subst c
    change inner ℂ (modeVector d.val e) (modeVector d.val f)=0
    exact vector_orthogonal d.val e f (fun H=>h (by subst f;rfl))
  · have F:s.1.val≠t.1.val:=fun J=>E (Subtype.ext J)
    exact different_degree F ((pure_mem _ _).mp (actual_highest_charge k J s)).1
      ((pure_mem _ _).mp (actual_highest_charge k J t)).1
theorem actual_vectors_independent:LinearIndependent ℂ (angularVector k J):=
  linearIndependent_of_ne_zero_of_inner_eq_zero (actual_vector_nonzero k J)
    (fun i j h=>physical_vector_orthogonal k J i j h)
theorem actual_vectors_faithful:Function.Injective (angularVector k J):=(actual_vectors_independent k J).injective
def actualWaveCollection {N:ℕ} (s:AngularCollection k J N):Multiset (H 0):=
  s.val.map (angularVector k J)
theorem true_collection_faithful {N:ℕ}:Function.Injective (actualWaveCollection k J (N:=N)):=by
  intro s t E
  exact Subtype.ext (Multiset.map_injective (actual_vectors_faithful k J) E)
theorem wave_count {N:ℕ} (s:AngularCollection k J N):(actualWaveCollection k J s).card≤N:=by
  rw [actualWaveCollection,Multiset.card_map]
  exact s.property.2
end AdS4CFT3.D4FluxActualProtectedAngularModeFaithfulness
#print axioms AdS4CFT3.D4FluxActualProtectedAngularModeFaithfulness.true_collection_faithful
