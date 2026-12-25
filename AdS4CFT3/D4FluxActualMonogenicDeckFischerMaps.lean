import AdS4CFT3.D4FluxActualSpinDeckDiracCovariance
import AdS4CFT3.D4FluxActualOrdinaryRankFromScalarFischer

/-! # True all-k ordinary monogenic rank via deck-preserving harmonic Fischer split

The actual fixed-Weyl harmonic sector has a direct sum rank
from eight shifted scalar Haar harmonic lens sectors. Its
Cartesian Fischer decomposition is built from the true
Dirac and normal slash maps, now known to preserve the
same physical deck character. Restrict the exact linear
equivalence to these genuine sectors, including the
opposite chirality lower term. This gives an exact
all-level refined ordinary monogenic multiplicity
recursively, without a representation branching table
or a separate historical rank computation.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualMonogenicDeckFischerRank
open D4FluxActualSpinHarmonicDeckRank (selectedField selected_add selected_smul deckField harmonicDeck harmonicDeck_mem explicit_harmonic_rank)
open D4FluxActualSpinDeckDiracCovariance (dirac_physical slash_physical selected_sub)
open D4FluxActualOrdinaryRankFromScalarFischer (MS MS_mem upperMap lowerMap upper_in_MS lower_in_MS pair_in_HS fischerEquiv ground_equal)
open D4FluxActualHarmonicSpinorFiniteSpace (HS)
open D4FluxActualFermionCentralCharacter (fockWeight)
open D4FluxActualScalarExplicitResidues (allowed biformRank)
open D4FluxRaritaActualPolynomialOps (F actual)
open D4FluxRaritaWeylCliffordAlgebra (D slash)
open D4FluxEightCliffordChiralRealization (Ket)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 110000

def monoDeck (b:Bool) (n k:ℕ) (m:ℤ):Submodule ℂ F:=MS b n⊓deckField k m
theorem monoDeck_mem (b:Bool) (n k:ℕ) (m:ℤ) (f:F):
    f∈monoDeck b n k m↔f∈MS b n∧selectedField k m f:=Iff.rfl
instance monoDeckFinite (b:Bool) (n k:ℕ) (m:ℤ):FiniteDimensional ℂ (monoDeck b n k m):=
  Submodule.finiteDimensional_of_le (show monoDeck b n k m≤MS b n from inf_le_left)

theorem lower_deck {k:ℕ} (hk:0<k) {m:ℤ} {f:F} (n:ℕ)
    (h:selectedField k m f):selectedField k m (lowerMap n f):=
  selected_smul (dirac_physical hk h) _
theorem upper_deck {k:ℕ} (hk:0<k) {m:ℤ} {f:F} (n:ℕ)
    (h:selectedField k m f):selectedField k m (upperMap n f):=by
  have E:upperMap n f=f-slash actual (lowerMap n f):=by
    simp only [upperMap,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply]
  rw [E]
  exact selected_sub h (slash_physical hk (lower_deck hk n h))

def upperProject (b:Bool) (n k:ℕ) (hk:0<k) (m:ℤ):
    harmonicDeck b (n+1) k m→ₗ[ℂ]monoDeck b (n+1) k m where
  toFun f:=⟨upperMap n f.1,⟨upper_in_MS b n ⟨f.1,f.2.1⟩,upper_deck hk n f.2.2⟩⟩
  map_add' f g:=Subtype.ext (map_add (upperMap n) f.1 g.1)
  map_smul' a f:=Subtype.ext (map_smul (upperMap n) a f.1)
def lowerProject (b:Bool) (n k:ℕ) (hk:0<k) (m:ℤ):
    harmonicDeck b (n+1) k m→ₗ[ℂ]monoDeck (!b) n k m where
  toFun f:=⟨lowerMap n f.1,⟨lower_in_MS b n ⟨f.1,f.2.1⟩,lower_deck hk n f.2.2⟩⟩
  map_add' f g:=Subtype.ext (map_add (lowerMap n) f.1 g.1)
  map_smul' a f:=Subtype.ext (map_smul (lowerMap n) a f.1)

def splitMap (b:Bool) (n k:ℕ) (hk:0<k) (m:ℤ):
    harmonicDeck b (n+1) k m→ₗ[ℂ](monoDeck b (n+1) k m×monoDeck (!b) n k m):=
  (upperProject b n k hk m).prod (lowerProject b n k hk m)


end D4FluxActualMonogenicDeckFischerRank
#print axioms AdS4CFT3.D4FluxActualMonogenicDeckFischerRank.upperProject
