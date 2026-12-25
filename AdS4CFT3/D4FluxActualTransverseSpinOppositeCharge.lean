import AdS4CFT3.D4FluxActualTransverseKernelReflection
import AdS4CFT3.D4FluxActualTransverseHaarDeckRank

/-! # Genuine signed transverse lens spectra under charge reflection

The actual real coordinate-vector/Spin reflection is a true linear
involution on the monogenic Cartesian vector source. Its exact
tangency covariance restricts it to the real transverse kernel.
The actual null slot character calculation reverses every genuine
cyclic deck character. Transport this linear equivalence through
the true charged-kernel inclusion, unique coexact physical source
and both faithful signed physical Haar maps. All degrees, arbitrary
lens levels and specified equivariance are covered without a
separate representation branching argument.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTransverseSpinOppositeCharge
open D4FluxActualCartesianVectorSpinReflection (reflectVector reflectMono reflectMono_values mono_involution actual_tangent_reflection actual_vector_selected_reverse)
open D4FluxActualCartesianSpinHopfReflection (reflectCart)
open D4FluxActualTransverseRankFromScalarFischer (MonoVector values Kernel)
open D4FluxActualSpinVectorSlotCoordinates (physicalVectorSelected)
open D4FluxActualTransverseDeckTangencyRank (chargedKernel)
open D4FluxActualTransverseHaarDeckRank (actualKernel actualKernel_inj sourceWrite_selected preimage_selected negativeLensRep positiveLensRep negativeLensRep_inj positiveLensRep_inj lensTransverse)
open D4FluxActualCubicSpinorRank (Cube)
open D4FluxRaritaActualPolynomialOps (actual)
open D4FluxRaritaWeylCliffordAlgebra (tangency)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000

def actualSelected (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ):Submodule ℂ (Kernel b p):=
  LinearMap.range (actualKernel b p k hk m)

theorem selected_mem (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ) (w:Kernel b p):
    w∈actualSelected b p k hk m↔physicalVectorSelected k m (values b p w.val):=by
  constructor
  · rintro ⟨u,rfl⟩
    exact sourceWrite_selected b p k m u.val
  · exact preimage_selected b p k hk m w

theorem selected_reflected (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ) {w:Kernel b p}
    (h:w∈actualSelected b p k hk m):kernelReflect b p w∈actualSelected b p k hk (-m):=by
  apply (selected_mem b p k hk (-m) _).mpr
  rw [kernel_reflect_values]
  exact actual_vector_selected_reverse hk ((selected_mem b p k hk m w).mp h)

def actualSelectedReflect (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ):
    actualSelected b p k hk m≃ₗ[ℂ]actualSelected b p k hk (-m) where
  toFun w:=⟨kernelReflect b p w.val,selected_reflected b p k hk m w.2⟩
  invFun w:=⟨kernelReflect b p w.val,(selected_mem b p k hk m _).mpr (by
    rw [kernel_reflect_values]
    have E:=actual_vector_selected_reverse hk ((selected_mem b p k hk (-m) w.val).mp w.2)
    simpa only [neg_neg] using E)⟩
  left_inv w:=Subtype.ext (kernel_reflect_twice b p w.val)
  right_inv w:=Subtype.ext (kernel_reflect_twice b p w.val)
  map_add' u v:=Subtype.ext (map_add (kernelReflect b p) u.val v.val)
  map_smul' a u:=Subtype.ext (map_smul (kernelReflect b p) a u.val)

def chargedKernelEquiv (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ):
    chargedKernel b p k hk m≃ₗ[ℂ]actualSelected b p k hk m:=
  LinearEquiv.ofInjective (actualKernel b p k hk m) (actualKernel_inj b p k hk m)

def chargedKernelReflect (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ):
    chargedKernel b p k hk m≃ₗ[ℂ]chargedKernel b p k hk (-m):=
  (chargedKernelEquiv b p k hk m).trans
    ((actualSelectedReflect b p k hk m).trans (chargedKernelEquiv b p k hk (-m)).symm)

def signedLensRepEquiv (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ) (sgn:Bool):
    chargedKernel (if sgn then !b else b) p k hk m≃ₗ[ℂ]lensTransverse b p k hk m sgn:=by
  cases sgn
  · exact LinearEquiv.ofInjective (negativeLensRep b p k hk m) (negativeLensRep_inj b p k hk m)
  · exact LinearEquiv.ofInjective (positiveLensRep b p k hk m) (positiveLensRep_inj b p k hk m)

def actualSignedTransverseReflection (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ) (sgn:Bool):
    lensTransverse b p k hk m sgn≃ₗ[ℂ]lensTransverse b p k hk (-m) sgn:=
  (signedLensRepEquiv b p k hk m sgn).symm.trans
    ((chargedKernelReflect (if sgn then !b else b) p k hk m).trans (signedLensRepEquiv b p k hk (-m) sgn))

theorem actual_signed_transverse_opposite_rank (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ) (sgn:Bool):
    Module.finrank ℂ (lensTransverse b p k hk m sgn)=
      Module.finrank ℂ (lensTransverse b p k hk (-m) sgn):=
  (actualSignedTransverseReflection b p k hk m sgn).finrank_eq

end AdS4CFT3.D4FluxActualTransverseSpinOppositeCharge
#print axioms AdS4CFT3.D4FluxActualTransverseSpinOppositeCharge.actualSignedTransverseReflection
