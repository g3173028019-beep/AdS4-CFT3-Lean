import AdS4CFT3.D4FluxActualCartesianSpinHopfReflection
import AdS4CFT3.D4FluxActualHighestSpinHaarEquivalence
import AdS4CFT3.D4FluxActualOrdinaryHaarDeckRank

/-! # Actual ordinary Weyl spectra at opposite Hopf charges

Restrict the true Cartesian charge-reflection involution to the
fixed Weyl monogenic coefficient spaces and to their actual
geometric cyclic restrictions. The inverse is that same reflection,
not a separate dimension computation. Transport the resulting
linear equivalence through each faithful actual signed ordinary
Haar image. This proves the all-degree opposite-charge lens
symmetry and in particular the complementary extremal charge
edge from the previously derived genuine full positive edge.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualOrdinarySpinOppositeCharge
open D4FluxActualCartesianSpinHopfReflection (reflectCart cart_involution cart_reflect_monogenic cart_reflect_charge cart_reflect_selected)
open D4FluxActualHighestSpinHaarEquivalence (spinChargedSpace spinTop exact_top_rank)
open D4FluxActualMonogenicDeckFischerRank (monoDeck)
open D4FluxActualOrdinaryRankFromScalarFischer (MS)
open D4FluxActualOrdinaryHaarDeckRank (negativeDeckRep positiveDeckRep negativeDeckRep_inj positiveDeckRep_inj lensOrdinary)
open D4FluxActualSpinContinuousSpectrumCharge (totalCharged)
open D4FluxRaritaActualPolynomialOps (F)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 140000

def ordinaryCharge (b:Bool) (p:ℕ) (q:ℤ):Submodule ℂ F:=MS b p⊓spinChargedSpace q

def ordinaryChargeReflection (b:Bool) (p:ℕ) (q:ℤ):
    ordinaryCharge b p q≃ₗ[ℂ]ordinaryCharge b p (-q) where
  toFun f:=⟨reflectCart f.val,⟨cart_reflect_monogenic f.2.1,cart_reflect_charge f.2.2⟩⟩
  invFun f:=⟨reflectCart f.val,⟨cart_reflect_monogenic f.2.1,by
    change totalCharged q (reflectCart f.val)
    simpa only [neg_neg] using cart_reflect_charge f.2.2⟩⟩
  left_inv f:=Subtype.ext (cart_involution f.val)
  right_inv f:=Subtype.ext (cart_involution f.val)
  map_add' f g:=Subtype.ext (map_add reflectCart f.val g.val)
  map_smul' a f:=Subtype.ext (map_smul reflectCart a f.val)

theorem ordinary_opposite_rank (b:Bool) (p:ℕ) (q:ℤ):
    Module.finrank ℂ (ordinaryCharge b p q)=Module.finrank ℂ (ordinaryCharge b p (-q)):=
  (ordinaryChargeReflection b p q).finrank_eq

theorem complementary_extremal_rank (p:ℕ):
    Module.finrank ℂ (ordinaryCharge false p (-(p:ℤ)-2))=(p+3).choose 3:=by
  rw [show -(p:ℤ)-2= -((p:ℤ)+2) by ring,←ordinary_opposite_rank false p ((p:ℤ)+2)]
  exact exact_top_rank p

def ordinaryLensReflection (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ):
    monoDeck b p k m≃ₗ[ℂ]monoDeck b p k (-m) where
  toFun f:=⟨reflectCart f.val,⟨cart_reflect_monogenic f.2.1,cart_reflect_selected hk f.2.2⟩⟩
  invFun f:=⟨reflectCart f.val,⟨cart_reflect_monogenic f.2.1,
    by
      change D4FluxActualSpinHarmonicDeckRank.selectedField k m (reflectCart f.val)
      simpa only [neg_neg] using cart_reflect_selected hk f.2.2⟩⟩
  left_inv f:=Subtype.ext (cart_involution f.val)
  right_inv f:=Subtype.ext (cart_involution f.val)
  map_add' f g:=Subtype.ext (map_add reflectCart f.val g.val)
  map_smul' a f:=Subtype.ext (map_smul reflectCart a f.val)

def ordinaryLensRepEquiv (b:Bool) (p k:ℕ) (m:ℤ) (sgn:Bool):
    monoDeck (if sgn then !b else b) p k m≃ₗ[ℂ]lensOrdinary b p k m sgn:=by
  cases sgn
  · exact LinearEquiv.ofInjective (negativeDeckRep b p k m) (negativeDeckRep_inj b p k m)
  · exact LinearEquiv.ofInjective (positiveDeckRep b p k m) (positiveDeckRep_inj b p k m)

def actualSignedLensReflection (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ) (sgn:Bool):
    lensOrdinary b p k m sgn≃ₗ[ℂ]lensOrdinary b p k (-m) sgn:=
  (ordinaryLensRepEquiv b p k m sgn).symm.trans
    ((ordinaryLensReflection (if sgn then !b else b) p k hk m).trans (ordinaryLensRepEquiv b p k (-m) sgn))

theorem actual_signed_opposite_lens_rank (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ) (sgn:Bool):
    Module.finrank ℂ (lensOrdinary b p k m sgn)=
      Module.finrank ℂ (lensOrdinary b p k (-m) sgn):=
  (actualSignedLensReflection b p k hk m sgn).finrank_eq

end D4FluxActualOrdinarySpinOppositeCharge
#print axioms AdS4CFT3.D4FluxActualOrdinarySpinOppositeCharge.complementary_extremal_rank
#print axioms AdS4CFT3.D4FluxActualOrdinarySpinOppositeCharge.actualSignedLensReflection
