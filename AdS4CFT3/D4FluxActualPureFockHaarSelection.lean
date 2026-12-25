import AdS4CFT3.D4FluxActualPureFockSupportSelection
import AdS4CFT3.D4FluxActualOrdinaryHaarDeckRank
import AdS4CFT3.D4FluxActualSpinDeckProjection

/-! # Complete complex pure-ket lower-branch selection in the genuine Haar space

The previous exact four-direction Dirac criterion becomes a full
coefficient-support condition for arbitrary scalar superpositions.
For a genuine degree n+1 harmonic scalar times the given constant
ket, the lower Fischer coefficient maps to the actual positive
ordinary Haar branch. Its representative vanishes precisely when
every scalar coefficient occupies only annihilation directions.
The physical lens equivariance is kept by the same projection.
This removes any generic nonzero assumption for complex harmonics,
including charged holomorphic and mixed complex-structure modes.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualPureFockHaarSelection
open D4FluxActualPureFockDiracSelection
open D4FluxActualPureFockSupportSelection
open D4FluxActualOrdinaryRankFromScalarFischer (MS MS_mem upperMap lowerMap)
open D4FluxActualMonogenicDeckFischerRank (monoDeck lowerProject upperProject)
open D4FluxActualSpinHarmonicDeckRank (harmonicDeck harmonicDeck_mem selectedField)
open D4FluxActualOrdinaryHaarDeckRank (positiveDeckRep positiveDeckRep_inj negativeDeckRep)
open D4FluxActualOrdinaryHaarRankFromFischer (continuousHaar WeylHilbert)
open D4FluxActualScalarSpinNormIntertwiner (evaluated)
open D4FluxActualSpinDeckProjection (toCart_hom)
open D4FluxActualSpinDeckDiracCovariance (lift_agrees)
open D4FluxActualSpinNullCharacter (null_physical_iff)
open D4FluxActualScalarSpinChargeCoupling (residue)
open D4FluxActualFermionCentralCharacter (character fockWeight)
open D4FluxActualNullFormBasisCharge (polynomialWeight)
open D4FluxActualHarmonicSpinorFiniteSpace (HS HS_mem)
open D4FluxRaritaActualEulerHomogeneity (actual_hom_iff)
open D4FluxRaritaHopfPolynomialDirac (liftSubst lift_apply)
open D4FluxRaritaActualPolynomialOps (P F actual)
open D4FluxRaritaWeylCliffordAlgebra (Axis D slash)
open D4FluxRaritaPolynomialGrades (hom mono)
open D4FluxActualScalarSpinHarmonicCoupling (supported)
open D4FluxEightCliffordChiralRealization (Ket)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

theorem ket_degree (b:Bool) (s:Ket) (n:ℕ) {f:P} (hf:f.IsHomogeneous n):
    hom actual (n:ℂ) (liftSubst (ketField b s f)):=by
  rw [lift_agrees]
  apply toCart_hom
  apply (actual_hom_iff _ _).mpr
  intro c t
  by_cases E:c=b∧t=s
  · simpa only [ketField,if_pos E] using hf
  · simpa only [ketField,if_neg E] using (isHomogeneous_zero (σ:=Axis) (R:=ℂ) n)

theorem ket_chiral (b:Bool) (s:Ket) (f:P):
    supported b (liftSubst (ketField b s f)):=by
  intro c hc t
  simp [lift_apply,ketField,hc]

theorem actual_monogenic_iff (b:Bool) (s:Ket) (n:ℕ) {f:P} (hf:f.IsHomogeneous n):
    liftSubst (ketField b s f)∈MS b n↔annihilationSupported b s f:=by
  rw [MS_mem]
  exact ⟨fun h=>(actual_support_selection b s f).mp h.1.2,
    fun h=>⟨⟨ket_degree b s n hf,(actual_support_selection b s f).mpr h⟩,ket_chiral b s f⟩⟩

/-- The true geometric deck condition in a fixed pure ket, with no
    assumption that a particular null exponent survives the projection. -/
theorem pure_deck_iff (b:Bool) (s:Ket) {k:ℕ} (hk:0<k) (m:ℤ) (f:P):
    selectedField k m (liftSubst (ketField b s f))↔
      ∀e:Axis→₀ℕ,f.coeff e≠0→(k:ℤ)∣polynomialWeight e+fockWeight b s-m:=by
  rw [lift_agrees,null_physical_iff hk]
  constructor
  · intro H e he
    simpa [ketField,character] using H b s e (by simpa [ketField] using he)
  · intro H c t e E
    by_cases J:c=b∧t=s
    · obtain ⟨rfl,rfl⟩:=J
      exact H e (by simpa [ketField] using E)
    · simp [ketField,J] at E

theorem actual_selected_monogenic_iff (b:Bool) (s:Ket) (n:ℕ)
    {k:ℕ} (hk:0<k) (m:ℤ) {f:P} (hf:f.IsHomogeneous n):
    liftSubst (ketField b s f)∈monoDeck b n k m↔
      annihilationSupported b s f∧
        (∀e:Axis→₀ℕ,f.coeff e≠0→(k:ℤ)∣polynomialWeight e+fockWeight b s-m):=by
  change (_∈MS b n∧selectedField k m _)↔_
  rw [actual_monogenic_iff b s n hf,pure_deck_iff b s hk]

/-- In the true Hilbert-space positive branch the vanishing selection
    is exactly the four forbidden-axis support test, without a
    cancellation introduced by sphere restriction or normal slash. -/
theorem actual_positive_branch_zero_iff (b:Bool) (s:Ket) (n k:ℕ)
    (hk:0<k) (m:ℤ) (f:P)
    (h:liftSubst (ketField b s f)∈harmonicDeck b (n+1) k m):
    positiveDeckRep b n k m (lowerProject b n k hk m ⟨_,h⟩)=0↔
      annihilationSupported b s f:=by
  let x:harmonicDeck b (n+1) k m:=⟨_,h⟩
  change positiveDeckRep b n k m (lowerProject b n k hk m x)=0↔_
  rw [←map_zero (positiveDeckRep b n k m), (positiveDeckRep_inj b n k m).eq_iff]
  change lowerProject b n k hk m x=0↔_
  rw [←actual_support_selection b s f]
  constructor
  · intro E
    have W:=congrArg (fun v:monoDeck (!b) n k m=>v.val) E
    change (8+2*(n:ℂ))⁻¹ • D actual x.val=0 at W
    have NZ:(8+2*(n:ℂ))⁻¹≠0:=inv_ne_zero (by exact_mod_cast (by omega:8+2*n≠0))
    exact (smul_eq_zero.mp W).resolve_left NZ
  · intro E
    apply Subtype.ext
    change (8+2*(n:ℂ))⁻¹ • D actual x.val=0
    change D actual x.val=0 at E
    rw [E,smul_zero]

end D4FluxActualPureFockHaarSelection
#print axioms AdS4CFT3.D4FluxActualPureFockHaarSelection.actual_selected_monogenic_iff
#print axioms AdS4CFT3.D4FluxActualPureFockHaarSelection.actual_positive_branch_zero_iff
