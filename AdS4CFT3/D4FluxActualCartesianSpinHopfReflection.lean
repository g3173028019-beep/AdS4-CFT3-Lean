import AdS4CFT3.D4FluxActualNullSpinHopfReflectionCharge
import AdS4CFT3.D4FluxActualSpinContinuousSpectrumCharge
import AdS4CFT3.D4FluxActualSpinDeckProjection

/-! # True Cartesian Weyl reflection commutes with the actual linear angular operators

Transport the checked null reflection through the actual invertible
complex polynomial coordinate map. The resulting Cartesian linear
involution commutes with the genuine Dirac and normal slash
operators, preserves actual polynomial degree and Weyl support,
and reverses the full continuous integer charge and every actual
geometric deck residue. It therefore maps genuine monogenic
ordinary physical coefficient families to the opposite charge,
not merely equality of their tabulated multiplicities.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartesianSpinHopfReflection
open D4FluxActualNullSpinHopfReflection (reflectNull reflect_apply reflect_involution reflection_D reflection_slash)
open D4FluxActualNullSpinHopfReflectionCharge (reflect_charge reflect_residue)
open D4FluxActualSpinNullCharacter (toCart toNull cart_null null_cart selected_physical_iff)
open D4FluxActualSpinDeckProjection (toCart_hom toNull_hom toCart_support toNull_support)
open D4FluxActualSpinDeckDiracCovariance (lift_agrees)
open D4FluxActualSpinContinuousSpectrumCharge (totalCharged coefficient_character)
open D4FluxActualSpinHarmonicDeckRank (selectedField)
open D4FluxActualOrdinaryRankFromScalarFischer (MS MS_mem)
open D4FluxActualScalarSpinHarmonicCoupling (supported)
open D4FluxRaritaActualEulerHomogeneity (actual_hom_iff)
open D4FluxRaritaHopfPolynomialSlash (slash_intertwiner)
open D4FluxRaritaHopfPolynomialDirac (nullD D_intertwiner)
open D4FluxRaritaHopfPolynomialCharge (nullSlash)
open D4FluxRaritaActualPolynomialOps (F actual)
open D4FluxRaritaWeylCliffordAlgebra (D slash)
open D4FluxRaritaPolynomialGrades (hom)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 110000

def reflectCart:F→ₗ[ℂ]F:=toCart.comp (reflectNull.comp toNull)
theorem cart_apply (f:F):reflectCart f=toCart (reflectNull (toNull f)):=rfl

theorem cart_involution (f:F):reflectCart (reflectCart f)=f:=by
  rw [cart_apply,cart_apply,null_cart,reflect_involution,cart_null]

def cartReflectEquiv:F≃ₗ[ℂ]F:=
  LinearEquiv.ofLinear reflectCart reflectCart (LinearMap.ext cart_involution) (LinearMap.ext cart_involution)

theorem D_toCart (f:F):D actual (toCart f)=toCart (nullD f):=by
  rw [←lift_agrees f,D_intertwiner,lift_agrees]

theorem slash_toCart (f:F):slash actual (toCart f)=toCart (nullSlash f):=by
  rw [←lift_agrees f,slash_intertwiner,lift_agrees]

theorem actual_D_reflection (f:F):reflectCart (D actual f)=D actual (reflectCart f):=by
  have E:D actual f=toCart (nullD (toNull f)):=by
    conv_lhs=>rw [←cart_null f]
    rw [D_toCart]
  rw [cart_apply,cart_apply,E,null_cart,reflection_D,D_toCart]

theorem actual_slash_reflection (f:F):reflectCart (slash actual f)=slash actual (reflectCart f):=by
  have E:slash actual f=toCart (nullSlash (toNull f)):=by
    conv_lhs=>rw [←cart_null f]
    rw [slash_toCart]
  rw [cart_apply,cart_apply,E,null_cart,reflection_slash,slash_toCart]

theorem null_reflect_hom {n:ℕ} {f:F} (H:hom actual (n:ℂ) f):
    hom actual (n:ℂ) (reflectNull f):=by
  apply (actual_hom_iff _ _).mpr
  intro c s
  rw [reflect_apply]
  exact (((actual_hom_iff _ _).mp H c _).rename_isHomogeneous).C_mul _

theorem cart_reflect_hom {n:ℕ} {f:F} (H:hom actual (n:ℂ) f):
    hom actual (n:ℂ) (reflectCart f):=
  toCart_hom (null_reflect_hom (toNull_hom H))

theorem null_reflect_support {b:Bool} {f:F} (H:supported b f):supported b (reflectNull f):=by
  intro c C s
  rw [reflect_apply,H c C _,map_zero,mul_zero]

theorem cart_reflect_support {b:Bool} {f:F} (H:supported b f):supported b (reflectCart f):=
  toCart_support (null_reflect_support (toNull_support H))

theorem cart_reflect_monogenic {b:Bool} {n:ℕ} {f:F} (H:f∈MS b n):
    reflectCart f∈MS b n:=by
  have W:=(MS_mem b n _).mp H
  apply (MS_mem b n _).mpr
  refine ⟨⟨cart_reflect_hom W.1.1,?_⟩,cart_reflect_support W.2⟩
  rw [←actual_D_reflection,W.1.2,map_zero]

theorem cart_reflect_charge {q:ℤ} {f:F} (H:totalCharged q f):
    totalCharged (-q) (reflectCart f):=by
  apply (coefficient_character _ _).mpr
  rw [cart_apply,null_cart]
  exact reflect_charge ((coefficient_character _ _).mp H)

theorem cart_reflect_selected {k:ℕ} (hk:0<k) {m:ℤ} {f:F} (H:selectedField k m f):
    selectedField k (-m) (reflectCart f):=by
  apply (selected_physical_iff hk _ _).mpr
  rw [cart_apply,null_cart]
  exact reflect_residue ((selected_physical_iff hk _ _).mp H)

end D4FluxActualCartesianSpinHopfReflection
#print axioms AdS4CFT3.D4FluxActualCartesianSpinHopfReflection.actual_D_reflection
#print axioms AdS4CFT3.D4FluxActualCartesianSpinHopfReflection.cart_reflect_charge
