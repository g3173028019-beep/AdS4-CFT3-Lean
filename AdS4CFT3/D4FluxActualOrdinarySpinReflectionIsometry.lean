import AdS4CFT3.D4FluxActualSpinHopfReflectionHaar
import AdS4CFT3.D4FluxActualOrdinarySpinOppositeCharge

/-! # True unitary reflection of both physical signed ordinary lens layers

The actual Weyl Haar reflection is the measured real sphere
rotation together with the true signed Fock complement.
The earlier opposite-charge linear equivalence on the
geometric lens source therefore preserves the genuine Hermitian
inner product of the physical negative signed ordinary branch.
For the positive branch, use the actual commuting normal slash
before applying the same measured reflection. This establishes
actual field inner-product preservation, beyond equality of ranks.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualOrdinarySpinReflectionIsometry
open D4FluxActualOrdinarySpinOppositeCharge (ordinaryLensReflection ordinaryLensRepEquiv actualSignedLensReflection)
open D4FluxActualSpinHopfReflectionHaar (actual_Hilbert_reflection)
open D4FluxActualCartesianSpinHopfReflection (reflectCart actual_slash_reflection)
open D4FluxActualMonogenicDeckFischerRank (monoDeck)
open D4FluxActualOrdinaryHaarDeckRank (negativeDeckRep positiveDeckRep lensOrdinary)
open D4FluxActualOrdinaryHaarRankFromFischer (continuousHaar positive_rep_is_slash)
open D4FluxActualScalarSpinNormIntertwiner (evaluated)
open D4FluxRaritaActualPolynomialOps (actual)
open D4FluxRaritaWeylCliffordAlgebra (slash)
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

theorem actual_negative_inner_preservation (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ)
    (u v:monoDeck b p k m):
    inner ℂ (negativeDeckRep b p k (-m) (ordinaryLensReflection b p k hk m u))
      (negativeDeckRep b p k (-m) (ordinaryLensReflection b p k hk m v))=
    inner ℂ (negativeDeckRep b p k m u) (negativeDeckRep b p k m v):=by
  change inner ℂ (continuousHaar (evaluated b (reflectCart u.val)))
    (continuousHaar (evaluated b (reflectCart v.val)))=
    inner ℂ (continuousHaar (evaluated b u.val)) (continuousHaar (evaluated b v.val))
  exact actual_Hilbert_reflection b u.val v.val

theorem actual_positive_inner_preservation (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ)
    (u v:monoDeck (!b) p k m):
    inner ℂ (positiveDeckRep b p k (-m) (ordinaryLensReflection (!b) p k hk m u))
      (positiveDeckRep b p k (-m) (ordinaryLensReflection (!b) p k hk m v))=
    inner ℂ (positiveDeckRep b p k m u) (positiveDeckRep b p k m v):=by
  simp only [positiveDeckRep,LinearMap.comp_apply,positive_rep_is_slash]
  change inner ℂ (continuousHaar (evaluated b (slash actual (reflectCart u.val))))
    (continuousHaar (evaluated b (slash actual (reflectCart v.val))))=
    inner ℂ (continuousHaar (evaluated b (slash actual u.val))) (continuousHaar (evaluated b (slash actual v.val)))
  rw [←actual_slash_reflection,←actual_slash_reflection]
  exact actual_Hilbert_reflection b (slash actual u.val) (slash actual v.val)

theorem actual_reflection_on_rep (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ) (sgn:Bool)
    (u:monoDeck (if sgn then !b else b) p k m):
    actualSignedLensReflection b p k hk m sgn (ordinaryLensRepEquiv b p k m sgn u)=
      ordinaryLensRepEquiv b p k (-m) sgn (ordinaryLensReflection (if sgn then !b else b) p k hk m u):=by
  unfold actualSignedLensReflection
  simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

theorem actual_signed_lens_unitary (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ) (sgn:Bool)
    (u v:lensOrdinary b p k m sgn):
    inner ℂ (actualSignedLensReflection b p k hk m sgn u)
      (actualSignedLensReflection b p k hk m sgn v)=inner ℂ u v:=by
  obtain ⟨x,rfl⟩:=(ordinaryLensRepEquiv b p k m sgn).surjective u
  obtain ⟨y,rfl⟩:=(ordinaryLensRepEquiv b p k m sgn).surjective v
  rw [actual_reflection_on_rep,actual_reflection_on_rep]
  cases sgn
  · exact actual_negative_inner_preservation b p k hk m x y
  · exact actual_positive_inner_preservation b p k hk m x y

end D4FluxActualOrdinarySpinReflectionIsometry
#print axioms AdS4CFT3.D4FluxActualOrdinarySpinReflectionIsometry.actual_signed_lens_unitary
