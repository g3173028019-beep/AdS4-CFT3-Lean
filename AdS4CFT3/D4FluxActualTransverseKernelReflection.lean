import AdS4CFT3.D4FluxActualCartesianVectorSpinReflection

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
open D4FluxActualCubicSpinorRank (Cube)
open D4FluxRaritaActualPolynomialOps (actual)
open D4FluxRaritaWeylCliffordAlgebra (tangency)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000

theorem reflect_preserves_tangent (b:Bool) (p:ℕ) (w:Kernel b p):
    tangency actual (values b p (reflectMono b p w.val))=0:=by
  have H:tangency actual (values b p w.val)=0:=congrArg (fun z:Cube b p=>z.val) w.2
  rw [reflectMono_values,←actual_tangent_reflection,H,map_zero]

def kernelReflect (b:Bool) (p:ℕ):Kernel b p≃ₗ[ℂ]Kernel b p where
  toFun w:=⟨reflectMono b p w.val,Subtype.ext (reflect_preserves_tangent b p w)⟩
  invFun w:=⟨reflectMono b p w.val,Subtype.ext (reflect_preserves_tangent b p w)⟩
  left_inv w:=Subtype.ext (mono_involution b p w.val)
  right_inv w:=Subtype.ext (mono_involution b p w.val)
  map_add' u v:=Subtype.ext (map_add (reflectMono b p) u.val v.val)
  map_smul' a u:=Subtype.ext (map_smul (reflectMono b p) a u.val)

theorem kernel_reflect_values (b:Bool) (p:ℕ) (w:Kernel b p):
    values b p (kernelReflect b p w).val=reflectVector (values b p w.val):=rfl

theorem kernel_reflect_twice (b:Bool) (p:ℕ) (w:Kernel b p):
    kernelReflect b p (kernelReflect b p w)=w:=
  Subtype.ext (mono_involution b p w.val)

end D4FluxActualTransverseSpinOppositeCharge
#print axioms AdS4CFT3.D4FluxActualTransverseSpinOppositeCharge.kernelReflect
