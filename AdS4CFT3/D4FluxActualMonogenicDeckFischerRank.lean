import AdS4CFT3.D4FluxActualMonogenicDeckFischerMaps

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
set_option maxHeartbeats 250000

theorem split_inj (b:Bool) (n k:ℕ) (hk:0<k) (m:ℤ):
    Function.Injective (splitMap b n k hk m):=by
  intro f g E
  apply Subtype.ext
  have U:upperMap n f.1=upperMap n g.1:=
    congrArg (fun x:monoDeck b (n+1) k m×monoDeck (!b) n k m=>x.1.1) E
  have V:lowerMap n f.1=lowerMap n g.1:=
    congrArg (fun x:monoDeck b (n+1) k m×monoDeck (!b) n k m=>x.2.1) E
  have Q:(fischerEquiv b n) ⟨f.1,f.2.1⟩=(fischerEquiv b n) ⟨g.1,g.2.1⟩:=
    Prod.ext (Subtype.ext U) (Subtype.ext V)
  exact congrArg (fun x:HS b (n+1)=>x.1) ((fischerEquiv b n).injective Q)

theorem split_surj (b:Bool) (n k:ℕ) (hk:0<k) (m:ℤ):
    Function.Surjective (splitMap b n k hk m):=by
  rintro ⟨u,v⟩
  let a:MS b (n+1):=⟨u.1,u.2.1⟩
  let z:MS (!b) n:=⟨v.1,v.2.1⟩
  let w:HS b (n+1):=(fischerEquiv b n).symm (a,z)
  have W:w.1∈deckField k m:=selected_add u.2.2 (slash_physical hk v.2.2)
  let f:harmonicDeck b (n+1) k m:=⟨w.1,w.2,W⟩
  refine ⟨f,?_⟩
  have E: (fischerEquiv b n) w=(a,z):=(fischerEquiv b n).apply_symm_apply _
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun x:MS b (n+1)×MS (!b) n=>x.1.1) E
  · apply Subtype.ext
    exact congrArg (fun x:MS b (n+1)×MS (!b) n=>x.2.1) E

def restrictedFischer (b:Bool) (n k:ℕ) (hk:0<k) (m:ℤ):
    harmonicDeck b (n+1) k m≃ₗ[ℂ](monoDeck b (n+1) k m×monoDeck (!b) n k m):=
  LinearEquiv.ofBijective (splitMap b n k hk m) ⟨split_inj b n k hk m,split_surj b n k hk m⟩

theorem true_recurrence (b:Bool) (n k:ℕ) (hk:0<k) (m:ℤ):
    Module.finrank ℂ (monoDeck b (n+1) k m)+Module.finrank ℂ (monoDeck (!b) n k m)=
      Module.finrank ℂ (harmonicDeck b (n+1) k m):=by
  have E:=(restrictedFischer b n k hk m).finrank_eq
  rw [Module.finrank_prod] at E
  exact E.symm

theorem deck_ground (b:Bool) (k:ℕ) (m:ℤ):monoDeck b 0 k m=harmonicDeck b 0 k m:=by
  unfold monoDeck harmonicDeck
  rw [ground_equal]

def harmonicMultiplicity (b:Bool) (n k:ℕ) (m:ℤ):ℕ:=
  ∑s:Ket,∑a∈allowed n k (m-fockWeight b s),biformRank a (n-a)
def monogenicMultiplicity (k:ℕ) (m:ℤ):ℕ→Bool→ℕ
  | 0,b=>harmonicMultiplicity b 0 k m
  | n+1,b=>harmonicMultiplicity b (n+1) k m-monogenicMultiplicity k m n (!b)

theorem exact_monogenic_deck_rank (n:ℕ) (b:Bool) {k:ℕ} (hk:0<k) (m:ℤ):
    Module.finrank ℂ (monoDeck b n k m)=monogenicMultiplicity k m n b:=by
  induction n generalizing b with
  | zero =>
    rw [deck_ground,explicit_harmonic_rank b 0 k hk m]
    rfl
  | succ n IH =>
    have E:=true_recurrence b n k hk m
    rw [IH (!b),explicit_harmonic_rank b (n+1) k hk m] at E
    exact Nat.eq_sub_of_add_eq E

end D4FluxActualMonogenicDeckFischerRank
#print axioms AdS4CFT3.D4FluxActualMonogenicDeckFischerRank.exact_monogenic_deck_rank
