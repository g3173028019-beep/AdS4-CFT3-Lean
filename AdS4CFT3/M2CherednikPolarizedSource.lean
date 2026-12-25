import AdS4CFT3.M2ProtectedSourceShuffles
import AdS4CFT3.M2CherednikSymmetricCurrent
/-! # Identification with the coefficient of the physical noncommuting source
On each true brane use the original position multiplication and Dunkl D.
The polarized current is the coefficient of Σᵢ(xᵢ+tDᵢ)^(a+b).
Its binomial normalization comes from the actual number of distinct
orderings. Only then do we apply the Weyl projector, with physical
identity e. This rules out an arbitrary associated-graded lift. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2CherednikPBW
open Finset MvPolynomial M2ProtectedSourceShuffles
open M2DunklFinite (D averaged)
variable {N:ℕ}

theorem counts_fill_length (l:List Bool):positionNumber l+momentumNumber l=l.length:=by
  induction l with
  | nil=>rfl
  | cons h l ih=>cases h <;>simp [momentumNumber,positionNumber] at * <;>omega

theorem content_is_shuffle {a b:ℕ}{l:List Bool}:
    l∈orderings a b ↔ positionNumber l=a∧momentumNumber l=b:=by
  refine ⟨shuffle_content,?_⟩
  intro h;apply List.mem_toFinset.mpr;apply List.mem_permutations.mpr
  apply List.perm_iff_count.mpr;intro x
  cases x
  · simpa [normalSequence,List.count_replicate,positionNumber] using h.1
  · simpa [normalSequence,List.count_replicate,momentumNumber] using h.2

theorem shuffle_is_coefficient (a b:ℕ):orderings a b=strings (a+b) b:=by
  ext l;rw [content_is_shuffle,correct_strings]
  have e:=counts_fill_length l
  change (_∧momentumNumber l=b) ↔ l.length=a+b∧momentumNumber l=b
  omega

theorem multiplicity_of_ordering (a b:ℕ):(orderings a b).card=(a+b).choose b:=by
  rw [shuffle_is_coefficient,count_strings]

theorem microscopic_is_source_word (c:ℂ)(i:Fin N)(l:List Bool):
    microscopicWord c i l=word (posOp (X i)) (D c i) l:=by
  induction l with
  | nil=>rfl
  | cons h l ih=>cases h <;>simp only [microscopicWord,word,ih]

def protectedSource (N:ℕ)(c:ℂ)(r:ℕ):Polynomial (Op N):=
  ∑i:Fin N,(pencil (posOp (X i)) (D c i))^r

def sourceCurrent (N:ℕ)(c:ℂ)(a b:ℕ):Op N:=
  ((a+b).choose b:ℂ)⁻¹ • ((protectedSource N c (a+b)).coeff b*averaged N)

theorem current_is_normalized_source (c:ℂ)(a b:ℕ):
    symmetricCurrent N c a b=sourceCurrent N c a b:=by
  unfold symmetricCurrent sourceCurrent
  rw [multiplicity_of_ordering,shuffle_is_coefficient];congr 1
  simp only [protectedSource,Polynomial.finsetSum_coeff,source_coefficient,traceOrdering,
    microscopic_is_source_word,←Finset.sum_mul]
  congr 1;rw [Finset.sum_comm]

theorem protected_source_has_true_symbol (c:ℂ)(a b:ℕ):
    sourceCurrent N c a b-normalizedMap N c (GeometricTrace.moment N (a,b))∈strictlyBelow N c b:=by
  rw [←current_is_normalized_source];exact symmetrized_leading_symbol c a b

theorem protected_source_is_spherical (c:ℂ)(a b:ℕ):sourceCurrent N c a b∈physicalCarrier N c:=by
  rw [←current_is_normalized_source];exact symmetrized_is_physical c a b

#print axioms current_is_normalized_source
#print axioms protected_source_has_true_symbol
end AdS4CFT3.M2CherednikPBW
