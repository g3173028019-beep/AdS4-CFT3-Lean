import AdS4CFT3.D4FluxActualSpinVectorSlotCoordinates
import AdS4CFT3.D4FluxActualSpinDeckProjection

/-! # Actual vector slot deck projection intertwines true tangency

The physical null coframe vector-slot write map turns the
actual Cartesian tangency sum into multiplication by the
actual null coordinate in each slot. Combining this with
the proved invertible null polynomial substitution yields
the canonical actual null polynomial tangency contraction.

Project each genuine vector slot onto its shifted physical
spinor deck sector. In null coordinates the checked finite
mask–tangency commutation then implies exact commutation
with the genuine Cartesian tangent map. This is the missing
actual charge-preserving preimage step, and uses the newly
proved physical field projector rather than rebuilding the
whole historical charged RS rank closure.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualSpinVectorDeckTangency
open D4FluxActualSpinVectorSlotCoordinates (readSlots writeSlots read_write write_read SlotSource)
open D4FluxActualSpinDeckProjection (project project_formula project_fixed)
open D4FluxActualSpinDeckDiracCovariance (pred same_sign)
open D4FluxActualSpinNullCharacter (toCart toNull cart_null)
open D4FluxActualNullCoframeTransform (Coframe realCov nullCov nullX nullify nullify_map polynomialTransform poly_X weight)
open D4FluxRaritaHopfNullClifford (vectorWeight)
open D4FluxRaritaHopfPolynomialProjection (nullTangent vectorMask mask coeff_mask tangent_mask)
open D4FluxRaritaActualPolynomialOps (P F actual x x_apply)
open D4FluxRaritaWeylCliffordAlgebra (Axis tangency)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000

/-- Contract a real covector with the actual Cartesian coordinate. -/
def columnLinear:Coframe→ₗ[ℂ] P where
  toFun v:=∑a:Axis,v a • X a
  map_add' v w:=by simp [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' r v:=by simp [Pi.smul_apply,Finset.smul_sum,smul_smul]

theorem column_basis (i:Axis):columnLinear (realCov i)=X i:=by
  change (∑a:Axis,(realCov i a) • X a)=X i
  rw [Finset.sum_eq_single i]
  · simp [realCov,D4FluxActualAmbientExteriorForms.basis]
  · intro a _ h
    simp [realCov,D4FluxActualAmbientExteriorForms.basis,Pi.single_eq_of_ne h]
  · simp

theorem null_column (i:Axis):(∑a:Axis,C (nullCov i a)*X a)=nullX i:=by
  calc
    _=columnLinear (nullCov i):=by simp only [columnLinear,LinearMap.coe_mk,AddHom.coe_mk,smul_eq_C_mul]
    _=nullify (fun a=>columnLinear (realCov a)) i:=nullify_map columnLinear realCov i
    _=nullX i:=by simp only [column_basis,nullX]

/-- This is the true ambient normal contraction of the
physical vector-slot write map, not a definitionally new
tangent operator. -/
theorem tangency_null (w:Axis→F):
    tangency actual (writeSlots (fun i=>toCart (w i)))=toCart (nullTangent w):=by
  funext c s
  have XX (a:Axis):actual.X a=x a:=rfl
  simp only [tangency,Finset.sum_apply,XX,x_apply,writeSlots,Pi.smul_apply,smul_eq_C_mul,toCart,LinearMap.coe_mk,AddHom.coe_mk,nullTangent]
  simp only [map_sum,map_mul,poly_X,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _=(∑a:Axis,C (nullCov i a)*X a)*polynomialTransform (w i c s):=by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _=_:=by rw [null_column]

def slotProject (k:ℕ) (m:ℤ) (w:Axis→F):Axis→F:=
  writeSlots (fun i=>project k (m-weight i) (readSlots w i))

theorem shift_pred (k:ℕ) (m:ℤ) (i:Axis):
    (fun q=>pred k m (q+vectorWeight i))=pred k (m-weight i):=by
  funext q
  unfold pred
  rw [same_sign,show q+weight i-m=q-(m-weight i) by ring]

theorem read_null_mask (k:ℕ) (m:ℤ) (w:Axis→F):
    slotProject k m w=
      writeSlots (fun i=>toCart (vectorMask (pred k m) (fun j=>toNull (readSlots w j)) i)):=by
  unfold slotProject
  apply congrArg writeSlots
  funext i
  rw [project_formula,vectorMask]
  apply congrArg toCart
  funext c s
  ext e
  simp only [coeff_mask]
  let q:=D4FluxRaritaHopfPolynomialCharge.totalWeight c s e
  have E:pred k m (q+vectorWeight i)↔pred k (m-weight i) q:=
    Iff.of_eq (congrFun (shift_pred k m i) q)
  by_cases H:pred k (m-weight i) q
  · exact by rw [if_pos H,if_pos (E.mpr H)]
  · exact by rw [if_neg H,if_neg (fun J=>H (E.mp J))]

theorem slot_projection_tangency (k:ℕ) (m:ℤ) (w:Axis→F):
    tangency actual (slotProject k m w)=project k m (tangency actual w):=by
  let v:Axis→F:=fun i=>toNull (readSlots w i)
  have E:writeSlots (fun i=>toCart (v i))=w:=by
    change writeSlots (fun i=>toCart (toNull (readSlots w i)))=w
    simp only [cart_null,write_read]
  have T:tangency actual w=toCart (nullTangent v):=by
    rw [←E,tangency_null]
  rw [read_null_mask]
  change tangency actual (writeSlots (fun i=>toCart (vectorMask (pred k m) v i)))=_
  rw [tangency_null,tangent_mask,project_formula,T,D4FluxActualSpinNullCharacter.null_cart]

end D4FluxActualSpinVectorDeckTangency
#print axioms AdS4CFT3.D4FluxActualSpinVectorDeckTangency.slot_projection_tangency
