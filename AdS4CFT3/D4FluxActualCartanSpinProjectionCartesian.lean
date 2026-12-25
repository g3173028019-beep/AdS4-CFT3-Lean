import AdS4CFT3.D4FluxActualCartanSpinProjectionDirac
import AdS4CFT3.D4FluxActualCartanOrdinaryFischerSpaces
import AdS4CFT3.D4FluxActualSpinDeckProjection

/-! # True Cartesian four-Cartan-weight projection on monogenic fields

Conjugate the actual null coefficient mask by the genuine
invertible Cartesian polynomial coordinate transform. The
result is a genuine linear projection onto the four
geometric Spin characters, commuting with the original
Cartesian Dirac and normal Clifford maps. In particular
the original homogeneous monogenic Weyl sector is preserved.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanSpinProjectionCartesian
open D4FluxActualCartanSpinCoefficientProjection (spinProject spin_project_hom spin_project_weyl spin_project_charged spin_project_fixed)
open D4FluxActualCartanSpinProjectionDirac (true_null_D_project true_null_slash_project)
open D4FluxActualCartanOrdinaryFischerSpaces (cartanField coefficient_mem)
open D4FluxActualSpinPlaneDiracGeometry (actual_D_null actual_slash_null)
open D4FluxActualSpinDeckProjection (toCart_hom toNull_hom toCart_support toNull_support)
open D4FluxActualSpinNullCharacter (toCart toNull cartEquiv cart_null null_cart)
open D4FluxActualOrdinaryRankFromScalarFischer (MS MS_mem)
open D4FluxRaritaActualPolynomialOps (F actual)
open D4FluxRaritaWeylCliffordAlgebra (D slash radius2 slash_square)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

def cartanProject (q:Fin 4→ℤ):F→ₗ[ℂ]F:=toCart.comp ((spinProject q).comp toNull)

theorem cartan_project_formula (q:Fin 4→ℤ) (f:F):
    cartanProject q f=toCart (spinProject q (toNull f)):=rfl

theorem actual_cartan_project_charged (q:Fin 4→ℤ) (f:F):
    cartanProject q f∈cartanField q:=by
  apply (coefficient_mem _ _).mpr
  rw [cartan_project_formula,null_cart]
  exact spin_project_charged q _

theorem actual_cartan_project_fixed {q:Fin 4→ℤ} {f:F} (H:f∈cartanField q):
    cartanProject q f=f:=by
  rw [cartan_project_formula,spin_project_fixed ((coefficient_mem _ _).mp H),cart_null]

theorem actual_cartan_project_D (q:Fin 4→ℤ) (f:F):
    D actual (cartanProject q f)=cartanProject q (D actual f):=by
  apply cartEquiv.symm.injective
  change toNull (D actual (cartanProject q f))=toNull (cartanProject q (D actual f))
  rw [actual_D_null,cartan_project_formula,null_cart,true_null_D_project,←actual_D_null,
    cartan_project_formula,null_cart]

theorem actual_cartan_project_slash (q:Fin 4→ℤ) (f:F):
    slash actual (cartanProject q f)=cartanProject q (slash actual f):=by
  apply cartEquiv.symm.injective
  change toNull (slash actual (cartanProject q f))=toNull (cartanProject q (slash actual f))
  rw [actual_slash_null,cartan_project_formula,null_cart,true_null_slash_project,←actual_slash_null,
    cartan_project_formula,null_cart]

theorem actual_cartan_radius {q:Fin 4→ℤ} {f:F} (H:f∈cartanField q):radius2 actual f∈cartanField q:=by
  rw [←slash_square]
  exact D4FluxActualCartanOrdinaryFischerSpaces.cartan_slash
    (D4FluxActualCartanOrdinaryFischerSpaces.cartan_slash H)

theorem actual_cartan_project_MS (b:Bool) (n:ℕ) (q:Fin 4→ℤ) {f:F} (H:f∈MS b n):
    cartanProject q f∈MS b n:=by
  have E:=(MS_mem b n _).mp H
  apply (MS_mem b n _).mpr
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact toCart_hom (spin_project_hom (toNull_hom E.1.1) q)
  · rw [actual_cartan_project_D,E.1.2,map_zero]
  · exact toCart_support (spin_project_weyl (toNull_support E.2) q)

end D4FluxActualCartanSpinProjectionCartesian
#print axioms AdS4CFT3.D4FluxActualCartanSpinProjectionCartesian.actual_cartan_project_MS
