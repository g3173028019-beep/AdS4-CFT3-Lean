import AdS4CFT3.D4FluxActualMonogenicDeckFischerRank
import AdS4CFT3.D4FluxActualSpinDeckFieldAction
import AdS4CFT3.D4FluxActualOrdinaryHaarRankFromFischer

/-! # Actual two signed ordinary lens Haar ranks for all cyclic quotients

The selected monogenic coefficient space maps faithfully into
the already checked true ordinary Haar fields. Negative branch
evaluation has the actual geometric deck character by the
harmonic field-action equivalence. The positive normal branch
has exactly the same selection on its opposite-input-Weyl
polynomial: the true slash preserves the physical character,
and its inverse on this harmonic monogenic image is Dirac
divided by 8+2p. Thus these are precisely the selected actual
physical images and not only injected charge-labelled subsets.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualOrdinaryHaarDeckRank
open D4FluxActualMonogenicDeckFischerRank (monoDeck monoDeck_mem monogenicMultiplicity exact_monogenic_deck_rank)
open D4FluxActualSpinHarmonicDeckRank (selectedField selected_smul)
open D4FluxActualSpinDeckFieldAction (fieldTurn forward_deck converse_harmonic_deck)
open D4FluxActualSpinDeckDiracCovariance (dirac_physical slash_physical)
open D4FluxActualOrdinaryRankFromScalarFischer (MS MS_mem)
open D4FluxActualHarmonicSpinorFiniteSpace (HS HS_mem)
open D4FluxActualOrdinaryHaarRankFromFischer (WeylHilbert negativeRep positiveRep negative_inj positive_inj evaluatedMap slash_evaluation)
open D4FluxActualScalarSpinNormIntertwiner (evaluated)
open D4FluxActualScalarSpinHarmonicCoupling (slash_chiral)
open D4FluxActualRealScalarSpinGradientNorm (normalLift)
open D4FluxActualFormCircleCharacter (phase angle)
open D4FluxRaritaActualPolynomialOps (F actual)
open D4FluxRaritaWeylCliffordAlgebra (D slash)
open D4FluxRaritaPolynomialGrades (hom_slash slash_mono)
open D4FluxActualDiracLaplacianFischer (dirac_square)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere)
open D4FluxEightCliffordChiralRealization (Ket)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

theorem negative_exact_sector (b:Bool) (p k:ℕ) (m:ℤ) (f:MS b p):
    f.1∈monoDeck b p k m↔
      ∀n:Sphere,∀s:Ket,fieldTurn b (angle k) (evaluated b f.1) n s=
        phase m (angle k)*evaluated b f.1 s n:=by
  rw [monoDeck_mem]
  refine ⟨fun h=>forward_deck h.2,fun H=>⟨f.2,?_⟩⟩
  exact converse_harmonic_deck f.2.1 H

theorem slash_harmonic (b:Bool) (p:ℕ) (f:MS (!b) p):slash actual f.1∈HS b (p+1):=by
  have H:=(MS_mem (!b) p _).mp f.2
  have S:=slash_chiral H.2
  rw [Bool.not_not] at S
  apply (HS_mem b (p+1) _).mpr
  refine ⟨⟨?_,?_⟩,S⟩
  · rw [Nat.cast_succ]
    exact hom_slash H.1.1
  · rw [←dirac_square,slash_mono actual H.1,map_smul,H.1.2,smul_zero]

theorem positive_exact_sector (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ) (f:MS (!b) p):
    f.1∈monoDeck (!b) p k m↔
      ∀n:Sphere,∀s:Ket,fieldTurn b (angle k) (normalLift b (evaluated (!b) f.1)) n s=
        phase m (angle k)*normalLift b (evaluated (!b) f.1) s n:=by
  simp only [←slash_evaluation]
  rw [monoDeck_mem]
  constructor
  · intro H
    exact forward_deck (slash_physical hk H.2)
  · intro E
    refine ⟨f.2,?_⟩
    have H:=converse_harmonic_deck (slash_harmonic b p f) E
    have A:=dirac_physical hk H
    have M:=(MS_mem (!b) p _).mp f.2
    rw [slash_mono actual M.1] at A
    have Q:=selected_smul A (8+2*(p:ℂ))⁻¹
    have NZ:(8+2*(p:ℂ))≠0:=by exact_mod_cast (by omega:8+2*p≠0)
    rw [smul_smul,inv_mul_cancel₀ NZ,one_smul] at Q
    exact Q

def inclusion (b:Bool) (p k:ℕ) (m:ℤ):monoDeck b p k m→ₗ[ℂ]MS b p:=
  Submodule.inclusion (show monoDeck b p k m≤MS b p from inf_le_left)
theorem inclusion_inj (b:Bool) (p k:ℕ) (m:ℤ):Function.Injective (inclusion b p k m):=by
  intro f g E
  exact Subtype.ext (congrArg (fun x:MS b p=>x.1) E)

def negativeDeckRep (b:Bool) (p k:ℕ) (m:ℤ):monoDeck b p k m→ₗ[ℂ]WeylHilbert:=
  (negativeRep b p).comp (inclusion b p k m)
def positiveDeckRep (b:Bool) (p k:ℕ) (m:ℤ):monoDeck (!b) p k m→ₗ[ℂ]WeylHilbert:=
  (positiveRep b p).comp (inclusion (!b) p k m)
theorem negativeDeckRep_inj (b:Bool) (p k:ℕ) (m:ℤ):Function.Injective (negativeDeckRep b p k m):=
  (negative_inj b p).comp (inclusion_inj b p k m)
theorem positiveDeckRep_inj (b:Bool) (p k:ℕ) (m:ℤ):Function.Injective (positiveDeckRep b p k m):=
  (positive_inj b p).comp (inclusion_inj (!b) p k m)

def lensOrdinary (b:Bool) (p k:ℕ) (m:ℤ):Bool→Submodule ℂ WeylHilbert
  | false=>LinearMap.range (negativeDeckRep b p k m)
  | true=>LinearMap.range (positiveDeckRep b p k m)

theorem exact_lens_ordinary_rank (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ) (s:Bool):
    Module.finrank ℂ (lensOrdinary b p k m s)=monogenicMultiplicity k m p (if s then !b else b):=by
  cases s
  · change Module.finrank ℂ (LinearMap.range (negativeDeckRep b p k m))=monogenicMultiplicity k m p b
    rw [LinearMap.finrank_range_of_inj (negativeDeckRep_inj b p k m),exact_monogenic_deck_rank p b hk m]
  · change Module.finrank ℂ (LinearMap.range (positiveDeckRep b p k m))=monogenicMultiplicity k m p (!b)
    rw [LinearMap.finrank_range_of_inj (positiveDeckRep_inj b p k m),exact_monogenic_deck_rank p (!b) hk m]

end D4FluxActualOrdinaryHaarDeckRank
#print axioms AdS4CFT3.D4FluxActualOrdinaryHaarDeckRank.exact_lens_ordinary_rank
