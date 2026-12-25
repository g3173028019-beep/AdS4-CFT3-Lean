import AdS4CFT3.D4FluxActualHarmonicSpinorFiniteSpace
import AdS4CFT3.D4FluxActualTensorScalarDeckRank
import AdS4CFT3.D4FluxActualScalarExplicitResidues
import AdS4CFT3.D4FluxActualFermionCentralCharacter

/-! # True Fock harmonic spinor sector from shifted scalar lens layers

For the actual fixed-Weyl harmonic-spinor coefficient spaces,
the genuine simultaneous Hopf pullback acts on each scalar
coefficient together with the spin lift phase of its Fock
occupation weight. Thus requiring total deck character m
selects the true scalar eigencharacter m−w_b(s) in each
component, without a representation branching assumption.

The eight component scalar lens spaces were already counted
from actual charged harmonic polynomials and actual Haar
restriction. Construct the actual finite harmonic spinor
sector and its product linear equivalence; this gives the
charge-refined harmonic rather than monogenic rank. The
subsequent true Dirac Fischer decomposition must preserve this
selection, and will then give the refined monogenic recurrence.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualSpinHarmonicDeckRank
open D4FluxActualHarmonicSpinorFiniteSpace (HS HS_mem scalar_component harmonicEquiv fromComponents fromComponents_mem)
open D4FluxActualTensorVectorHarmonic (H H_mem)
open D4FluxActualTensorChargedRankSequence (scalarAction hs)
open D4FluxActualTensorExactReynolds (fixed fixed_character)
open D4FluxActualTensorScalarDeckRank (scalarDeckEquiv)
open D4FluxActualScalarLensRanks (scalarLensEquiv source)
open D4FluxActualScalarExplicitResidues (explicit_scalar_lens_rank allowed biformRank)
open D4FluxActualFermionCentralCharacter (fockWeight)
open D4FluxActualFormHopfPullback (polyRotate)
open D4FluxActualFormCircleCharacter (angle phase)
open D4FluxRaritaActualPolynomialOps (F P)
open D4FluxEightCliffordChiralRealization (Ket)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000

/-- Shifted scalar deck sector for an actual Fock spinor component. -/
abbrev SC (b:Bool) (n k:ℕ) (m:ℤ) (s:Ket):Submodule ℂ (H n):=
  fixed (scalarAction n) k (m-fockWeight b s)

theorem SC_mem (b:Bool) (n k:ℕ) (m:ℤ) (s:Ket) (f:H n):
    f∈SC b n k m s↔polyRotate (angle k) f.1=phase (m-fockWeight b s) (angle k) • f.1:=by
  rw [fixed_character]
  constructor
  · intro E
    exact congrArg Subtype.val E
  · intro E
    exact Subtype.ext E

/-- Actual full Cartesian spinor coefficients in the selected deck character. -/
def selectedField (k:ℕ) (m:ℤ) (f:F):Prop:=
  ∀c:Bool,∀s:Ket,polyRotate (angle k) (f c s)=phase (m-fockWeight c s) (angle k) • f c s

theorem selected_zero (k:ℕ) (m:ℤ):selectedField k m 0:=by
  intro c s
  simp
theorem selected_add {k:ℕ} {m:ℤ} {f g:F}
    (hf:selectedField k m f) (hg:selectedField k m g):selectedField k m (f+g):=by
  intro c s
  change polyRotate (angle k) (f c s+g c s)=_ • (f c s+g c s)
  rw [map_add,hf c s,hg c s,smul_add]
theorem selected_smul {k:ℕ} {m:ℤ} {f:F}
    (hf:selectedField k m f) (r:ℂ):selectedField k m (r • f):=by
  intro c s
  change polyRotate (angle k) (r • f c s)=_ • (r • f c s)
  rw [map_smul,hf c s,smul_comm]

def deckField (k:ℕ) (m:ℤ):Submodule ℂ F where
  carrier:={f|selectedField k m f}
  zero_mem':=selected_zero k m
  add_mem':=selected_add
  smul_mem' r f hf:=selected_smul hf r

def harmonicDeck (b:Bool) (n k:ℕ) (m:ℤ):Submodule ℂ F:=
  HS b n ⊓ deckField k m

theorem harmonicDeck_mem (b:Bool) (n k:ℕ) (m:ℤ) (f:F):
    f∈harmonicDeck b n k m↔f∈HS b n∧selectedField k m f:=Iff.rfl

def component (b:Bool) (n:ℕ) (f:HS b n) (s:Ket):H n:=
  ⟨f.1 b s,scalar_component n f.1 ((HS_mem b n f.1).mp f.2).1 b s⟩

theorem component_deck (b:Bool) (n k:ℕ) (m:ℤ)
    (f:harmonicDeck b n k m) (s:Ket):
    component b n ⟨f.1,f.2.1⟩ s∈SC b n k m s:=
  (SC_mem b n k m s _).mpr (f.2.2 b s)

theorem assemble_deck (b:Bool) (n k:ℕ) (m:ℤ) (v:∀s:Ket,SC b n k m s):
    fromComponents b n (fun s=>(v s).1) ∈ harmonicDeck b n k m:=by
  refine ⟨fromComponents_mem b n _,?_⟩
  intro c s
  change polyRotate (angle k) (fromComponents b n (fun t=>(v t).1) c s)=
    phase (m-fockWeight c s) (angle k) • fromComponents b n (fun t=>(v t).1) c s
  by_cases E:c=b
  · subst c
    simpa only [fromComponents,if_true] using (SC_mem b n k m s _).mp (v s).2
  · simp [fromComponents,E]

def deckEquiv (b:Bool) (n k:ℕ) (m:ℤ):
    harmonicDeck b n k m≃ₗ[ℂ](∀s:Ket,SC b n k m s) where
  toFun f s:=⟨component b n ⟨f.1,f.2.1⟩ s,component_deck b n k m f s⟩
  invFun v:=⟨fromComponents b n (fun s=>(v s).1),assemble_deck b n k m v⟩
  left_inv f:=by
    apply Subtype.ext
    funext c s
    have H:= (HS_mem b n f.1).mp f.2.1
    change fromComponents b n (fun t=>component b n ⟨f.1,f.2.1⟩ t) c s=f.1 c s
    by_cases E:c=b
    · subst c
      simp only [fromComponents,if_true,component]
    · simp only [fromComponents,if_neg E,H.2 c E s]
  right_inv v:=by
    funext s
    apply Subtype.ext
    apply Subtype.ext
    change fromComponents b n (fun t=>(v t).1) b s=(v s).1.1
    simp only [fromComponents,if_true]
  map_add' f g:=by
    funext s
    apply Subtype.ext
    apply Subtype.ext
    rfl
  map_smul' a f:=by
    funext s
    apply Subtype.ext
    apply Subtype.ext
    rfl

instance deckFinite (b:Bool) (n k:ℕ) (m:ℤ):FiniteDimensional ℂ (harmonicDeck b n k m):=
  Submodule.finiteDimensional_of_le (show harmonicDeck b n k m≤HS b n from inf_le_left)

theorem actual_harmonic_deck_rank (b:Bool) (n k:ℕ) (m:ℤ):
    Module.finrank ℂ (harmonicDeck b n k m)=∑s:Ket,hs n k (m-fockWeight b s):=by
  rw [(deckEquiv b n k m).finrank_eq,Module.finrank_pi_fintype]
  rfl

theorem scalar_exact (n k:ℕ) (hk:0<k) (q:ℤ):
    hs n k q=∑a∈allowed n k q,biformRank a (n-a):=by
  rw [hs,(scalarDeckEquiv n k q).finrank_eq]
  change Module.finrank ℂ (source n k q)=_
  rw [(scalarLensEquiv n k q).finrank_eq,explicit_scalar_lens_rank n hk q]

theorem explicit_harmonic_rank (b:Bool) (n k:ℕ) (hk:0<k) (m:ℤ):
    Module.finrank ℂ (harmonicDeck b n k m)=
      ∑s:Ket,∑a∈allowed n k (m-fockWeight b s),biformRank a (n-a):=by
  rw [actual_harmonic_deck_rank]
  apply Finset.sum_congr rfl
  intro s _
  exact scalar_exact n k hk (m-fockWeight b s)

end D4FluxActualSpinHarmonicDeckRank
#print axioms AdS4CFT3.D4FluxActualSpinHarmonicDeckRank.explicit_harmonic_rank
