import AdS4CFT3.D4FluxActualCartanVectorNullTangency
import AdS4CFT3.D4FluxActualCartanSpinProjectionCartesian

/-! # Four-weight vector projector on original real tangency operator

The genuine Cartesian vector-slot write/read map is
invertible, and the original real tangency operator is
precisely the null multiplication contraction under the
actual invertible polynomial change of coordinates. Apply
the exact four-weight coefficient filter in each actual
shifted vector slot. The resulting genuine vector projector
commutes with original real tangency to the full Cartan
projector on its original cubic Dirac target.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanVectorTangentProjection
open D4FluxActualCartanVectorNullTangency (shiftedVector vectorCartanMask actual_null_tangency_Cartan_project)
open D4FluxActualCartanSpinProjectionCartesian (cartanProject cartan_project_formula)
open D4FluxActualSpinVectorSlotCoordinates (readSlots writeSlots read_write write_read)
open D4FluxActualSpinVectorDeckTangency (tangency_null)
open D4FluxActualSpinNullCharacter (toNull toCart cart_null null_cart)
open D4FluxActualCartanSpinCoefficientProjection (spinProject)
open D4FluxRaritaHopfPolynomialProjection (nullTangent)
open D4FluxRaritaActualPolynomialOps (F actual)
open D4FluxRaritaWeylCliffordAlgebra (Axis tangency)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

def cartanSlotProject (q:Fin 4→ℤ) (w:Axis→F):Axis→F:=
  writeSlots (fun i=>cartanProject (shiftedVector q i) (readSlots w i))

theorem actual_cartan_slot_projection_tangency (q:Fin 4→ℤ) (w:Axis→F):
    tangency actual (cartanSlotProject q w)=cartanProject q (tangency actual w):=by
  let v:Axis→F:=fun i=>toNull (readSlots w i)
  have E:writeSlots (fun i=>toCart (v i))=w:=by
    change writeSlots (fun i=>toCart (toNull (readSlots w i)))=w
    simp only [cart_null,write_read]
  have T:tangency actual w=toCart (nullTangent v):=by
    rw [←E,tangency_null]
  have A:cartanSlotProject q w=writeSlots (fun i=>toCart (vectorCartanMask q v i)):=rfl
  rw [A,tangency_null,actual_null_tangency_Cartan_project,cartan_project_formula,T,null_cart]

end D4FluxActualCartanVectorTangentProjection
#print axioms AdS4CFT3.D4FluxActualCartanVectorTangentProjection.actual_cartan_slot_projection_tangency
