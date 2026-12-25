import AdS4CFT3.D4FluxActualMonogenicDeckFischerRank
import AdS4CFT3.D4FluxActualCubicSpinorRank

/-! # Genuine physical charge-restricted cubic Dirac target rank

The true cubic Fischer target (the image of transverse
monogenic vector tangency) splits into its harmonic remainder
and radius² times its last monogenic piece. Both true component
maps preserve the geometric spinor deck character, as do
reconstruction and exact inverse. Thus the independently
derived finite deck harmonic and monogenic ranks compute the
actual charge-specific tangency target, without the historical
charged three-term Fischer rank closure.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCubicDeckFischerRank
open D4FluxActualCubicSpinorRank (Cube cube_mem CMap restMap C_in_MS rest_in_HS splitEquiv restMap_apply CMap_apply scalar_a_ne)
open D4FluxActualMonogenicDeckFischerRank (monoDeck monogenicMultiplicity exact_monogenic_deck_rank harmonicMultiplicity)
open D4FluxActualSpinHarmonicDeckRank (selectedField selected_add selected_smul deckField harmonicDeck explicit_harmonic_rank)
open D4FluxActualSpinDeckDiracCovariance (dirac_physical radius_physical selected_sub)
open D4FluxActualOrdinaryRankFromScalarFischer (MS MS_mem)
open D4FluxActualHarmonicSpinorFiniteSpace (HS HS_mem)
open D4FluxActualDiracLaplacianFischer (dirac_square)
open D4FluxRaritaActualPolynomialOps (F actual)
open D4FluxRaritaWeylCliffordAlgebra (D radius2)
open D4FluxRaritaPolynomialGrades (hom_add hom_radius)
open D4FluxActualCubicChiralSupport (support_add support_radius)
open D4FluxRaritaCubicFischerSplit (Cpart rest radius_D2)
open D4FluxRaritaTangencyPreimages (a)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

def cubeDeck (b:Bool) (n k:ℕ) (m:ℤ):Submodule ℂ F:=Cube b n⊓deckField k m

theorem last_selected {k:ℕ} (hk:0<k) {m:ℤ} {f:F} (n:ℕ)
    (h:selectedField k m f):selectedField k m (CMap n f):=
  selected_smul (dirac_physical hk (dirac_physical hk h)) _

theorem rest_selected {k:ℕ} (hk:0<k) {m:ℤ} {f:F} (n:ℕ)
    (h:selectedField k m f):selectedField k m (restMap n f):=by
  have E:restMap n f=f-radius2 actual (CMap n f):=by
    simp only [D4FluxActualCubicSpinorRank.restMap,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply]
  rw [E]
  exact selected_sub h (radius_physical hk (last_selected hk n h))

def harmonicProject (b:Bool) (n k:ℕ) (hk:0<k) (m:ℤ):
    cubeDeck b n k m→ₗ[ℂ]harmonicDeck b (n+1) k m where
  toFun f:=⟨restMap n f.1,⟨rest_in_HS b n ⟨f.1,f.2.1⟩,rest_selected hk n f.2.2⟩⟩
  map_add' f g:=Subtype.ext (map_add (restMap n) f.1 g.1)
  map_smul' r f:=Subtype.ext (map_smul (restMap n) r f.1)

def lastProject (b:Bool) (n k:ℕ) (hn:0<n) (hk:0<k) (m:ℤ):
    cubeDeck b n k m→ₗ[ℂ]monoDeck b (n-1) k m where
  toFun f:=⟨CMap n f.1,⟨C_in_MS b n hn ⟨f.1,f.2.1⟩,last_selected hk n f.2.2⟩⟩
  map_add' f g:=Subtype.ext (map_add (CMap n) f.1 g.1)
  map_smul' r f:=Subtype.ext (map_smul (CMap n) r f.1)

def splitMap (b:Bool) (n k:ℕ) (hn:0<n) (hk:0<k) (m:ℤ):
    cubeDeck b n k m→ₗ[ℂ](harmonicDeck b (n+1) k m×monoDeck b (n-1) k m):=
  (harmonicProject b n k hk m).prod (lastProject b n k hn hk m)

theorem split_inj (b:Bool) (n k:ℕ) (hn:0<n) (hk:0<k) (m:ℤ):
    Function.Injective (splitMap b n k hn hk m):=by
  intro f g E
  apply Subtype.ext
  have U:restMap n f.1=restMap n g.1:=
    congrArg (fun x:harmonicDeck b (n+1) k m×monoDeck b (n-1) k m=>x.1.1) E
  have V:CMap n f.1=CMap n g.1:=
    congrArg (fun x:harmonicDeck b (n+1) k m×monoDeck b (n-1) k m=>x.2.1) E
  have Q:splitEquiv b n hn ⟨f.1,f.2.1⟩=splitEquiv b n hn ⟨g.1,g.2.1⟩:=
    Prod.ext (Subtype.ext U) (Subtype.ext V)
  exact congrArg (fun x:Cube b n=>x.1) ((splitEquiv b n hn).injective Q)

theorem split_surj (b:Bool) (n k:ℕ) (hn:0<n) (hk:0<k) (m:ℤ):
    Function.Surjective (splitMap b n k hn hk m):=by
  rintro ⟨u,v⟩
  let w:Cube b n:=(splitEquiv b n hn).symm (⟨u.1,u.2.1⟩,⟨v.1,v.2.1⟩)
  have E:= (splitEquiv b n hn).apply_symm_apply (⟨u.1,u.2.1⟩,⟨v.1,v.2.1⟩)
  have A:restMap n w.1=u.1:=congrArg (fun x:HS b (n+1)×MS b (n-1)=>x.1.1) E
  have B:CMap n w.1=v.1:=congrArg (fun x:HS b (n+1)×MS b (n-1)=>x.2.1) E
  rw [restMap_apply,rest] at A
  rw [CMap_apply] at B
  rw [B] at A
  have J:w.1=u.1+radius2 actual v.1:=sub_eq_iff_eq_add.mp A
  have H:w.1∈deckField k m:=by
    rw [show w.1=u.1+radius2 actual v.1 from J]
    exact selected_add u.2.2 (radius_physical hk v.2.2)
  let f:cubeDeck b n k m:=⟨w.1,w.2,H⟩
  refine ⟨f,?_⟩
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun x:HS b (n+1)×MS b (n-1)=>x.1.1) E
  · apply Subtype.ext
    exact congrArg (fun x:HS b (n+1)×MS b (n-1)=>x.2.1) E

def deckEquiv (b:Bool) (n k:ℕ) (hn:0<n) (hk:0<k) (m:ℤ):
    cubeDeck b n k m≃ₗ[ℂ](harmonicDeck b (n+1) k m×monoDeck b (n-1) k m):=
  LinearEquiv.ofBijective (splitMap b n k hn hk m) ⟨split_inj b n k hn hk m,split_surj b n k hn hk m⟩

theorem cube_deck_finite (b:Bool) (n k:ℕ) (hn:0<n) (hk:0<k) (m:ℤ):
    Module.Finite ℂ (cubeDeck b n k m):=
  Module.Finite.equiv (deckEquiv b n k hn hk m).symm

theorem exact_cubic_deck_rank (b:Bool) (n k:ℕ) (hn:0<n) (hk:0<k) (m:ℤ):
    Module.finrank ℂ (cubeDeck b n k m)=
      harmonicMultiplicity b (n+1) k m+monogenicMultiplicity k m (n-1) b:=by
  rw [(deckEquiv b n k hn hk m).finrank_eq,Module.finrank_prod,
    explicit_harmonic_rank b (n+1) k hk m,exact_monogenic_deck_rank (n-1) b hk m]
  rfl

end D4FluxActualCubicDeckFischerRank
#print axioms AdS4CFT3.D4FluxActualCubicDeckFischerRank.exact_cubic_deck_rank
