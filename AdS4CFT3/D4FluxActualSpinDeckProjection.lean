import AdS4CFT3.D4FluxActualSpinDeckDiracCovariance
import AdS4CFT3.D4FluxActualOrdinaryRankFromScalarFischer
import AdS4CFT3.D4FluxRaritaHopfPolynomialProjection
import AdS4CFT3.D4FluxActualNullFormGradedShell

/-! # Actual Cartesian finite deck projector for monogenic modes

Transport the genuine finite null monomial/Fock coefficient
mask through the invertible physical polynomial coordinate
transform. The mask preserves actual Cartesian homogeneous
degree, Weyl support and commutes with the genuine Dirac
operator. A selected polynomial is fixed. This exact projector
is the physical ingredient used to project a genuine
unrestricted tangency preimage into a prescribed deck sector.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualSpinDeckProjection
open D4FluxActualSpinDeckDiracCovariance (pred selection_iff lift_agrees)
open D4FluxActualSpinNullCharacter (toCart toNull cart_null null_cart null_physical_iff selected_physical_iff)
open D4FluxActualSpinHarmonicDeckRank (selectedField)
open D4FluxActualScalarSpinHarmonicCoupling (supported)
open D4FluxActualOrdinaryRankFromScalarFischer (MS MS_mem)
open D4FluxActualNullCoframeTransform (polynomialTransform polynomialInverse invX unnullify)
open D4FluxActualNullFormGradedShell (transformed_hom)
open D4FluxRaritaActualEulerHomogeneity (actual_hom_iff)
open D4FluxRaritaHopfPolynomialProjection (mask projection coeff_mask mask_selected mask_fixed D_mask)
open D4FluxRaritaHopfPolynomialDirac (nullD D_intertwiner)
open D4FluxRaritaActualPolynomialOps (P F actual)
open D4FluxRaritaWeylCliffordAlgebra (Axis D)
open D4FluxRaritaPolynomialGrades (hom mono)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

theorem invX_hom (i:Axis):(invX i).IsHomogeneous 1:=by
  unfold invX unnullify
  split
  · rw [MvPolynomial.smul_eq_C_mul]
    exact ((isHomogeneous_X _ _).add (isHomogeneous_X _ _)).C_mul _
  · rw [MvPolynomial.smul_eq_C_mul]
    exact ((isHomogeneous_X _ _).sub (isHomogeneous_X _ _)).C_mul _
theorem inverse_hom {p:P} {n:ℕ} (hp:p.IsHomogeneous n):
    (polynomialInverse p).IsHomogeneous n:=by
  have E:=hp.aeval invX invX_hom
  simpa only [polynomialInverse,one_mul] using E

theorem toCart_hom {f:F} {n:ℕ} (h:hom actual (n:ℂ) f):hom actual (n:ℂ) (toCart f):=by
  apply (actual_hom_iff _ _).mpr
  intro c s
  exact transformed_hom ((actual_hom_iff _ _).mp h c s)
theorem toNull_hom {f:F} {n:ℕ} (h:hom actual (n:ℂ) f):hom actual (n:ℂ) (toNull f):=by
  apply (actual_hom_iff _ _).mpr
  intro c s
  exact inverse_hom ((actual_hom_iff _ _).mp h c s)
theorem toCart_support {b:Bool} {f:F} (h:supported b f):supported b (toCart f):=by
  intro c hc s
  change polynomialTransform (f c s)=0
  rw [h c hc s,map_zero]
theorem toNull_support {b:Bool} {f:F} (h:supported b f):supported b (toNull f):=by
  intro c hc s
  change polynomialInverse (f c s)=0
  rw [h c hc s,map_zero]

theorem mask_hom (k:ℕ) (m:ℤ) {f:F} {n:ℕ} (h:hom actual (n:ℂ) f):
    hom actual (n:ℂ) (mask (pred k m) f):=by
  apply (actual_hom_iff _ _).mpr
  intro c s e E
  apply (actual_hom_iff _ _).mp h c s
  intro Z
  exact E (by rw [coeff_mask,Z];simp)
theorem mask_support (k:ℕ) (m:ℤ) {b:Bool} {f:F} (h:supported b f):
    supported b (mask (pred k m) f):=by
  intro c hc s
  ext e
  simp [coeff_mask,h c hc s]

def project (k:ℕ) (m:ℤ):F→ₗ[ℂ] F:=
  toCart.comp ((projection (pred k m)).comp toNull)

theorem project_formula (k:ℕ) (m:ℤ) (f:F):
    project k m f=toCart (mask (pred k m) (toNull f)):=rfl

theorem project_selected (k:ℕ) (hk:0<k) (m:ℤ) (f:F):
    selectedField k m (project k m f):=
  (null_physical_iff hk m _).mpr ((selection_iff k m _).mp (mask_selected _ _))
theorem project_fixed {k:ℕ} (hk:0<k) {m:ℤ} {f:F} (h:selectedField k m f):project k m f=f:=by
  rw [project_formula,mask_fixed _ _ ((selection_iff k m _).mpr ((selected_physical_iff hk m f).mp h)),cart_null]

theorem project_hom (k:ℕ) (m:ℤ) {f:F} {n:ℕ} (h:hom actual (n:ℂ) f):
    hom actual (n:ℂ) (project k m f):=
  toCart_hom (mask_hom k m (toNull_hom h))

theorem project_support (k:ℕ) (m:ℤ) {b:Bool} {f:F} (h:supported b f):
    supported b (project k m f):=
  toCart_support (mask_support k m (toNull_support h))

theorem cart_D (f:F):D actual (toCart f)=toCart (nullD f):=by
  rw [←lift_agrees, D_intertwiner,lift_agrees]
theorem null_D (f:F):toNull (D actual f)=nullD (toNull f):=by
  have E:=cart_D (toNull f)
  rw [cart_null] at E
  exact (congrArg toNull E).trans (null_cart _)

theorem project_D (k:ℕ) (m:ℤ) (f:F):
    D actual (project k m f)=project k m (D actual f):=by
  rw [project_formula,cart_D,D_mask,project_formula,null_D]

theorem project_MS (b:Bool) (n k:ℕ) (m:ℤ) {f:F} (h:f∈MS b n):project k m f∈MS b n:=by
  have H:=(MS_mem b n f).mp h
  apply (MS_mem b n _).mpr
  exact ⟨⟨project_hom k m H.1.1,by rw [project_D,H.1.2,map_zero]⟩,project_support k m H.2⟩

end D4FluxActualSpinDeckProjection
#print axioms AdS4CFT3.D4FluxActualSpinDeckProjection.project_MS
