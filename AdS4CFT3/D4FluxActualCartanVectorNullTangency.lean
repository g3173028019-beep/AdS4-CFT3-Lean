import AdS4CFT3.D4FluxActualCartanSpinCoefficientProjection
import AdS4CFT3.D4FluxActualSpinVectorDeckTangency

/-! # Genuine full Cartan vector-slot projection of actual null tangency

A true vector null slot contributes the additional doubled
weight twice its own individual orbital charge. Multiplying
by that slot's literal null coordinate adds exactly this
four-vector to the polynomial Spin character. Thus the
independently shifted Spin filters on the actual eight vector
slots commute with the genuine ambient normal contraction.
This is the coefficient-level preimage mechanism for
four-Cartan-weight transverse vector-spinor modes.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanVectorNullTangency
open D4FluxActualCartanSpinCoefficientProjection (spinProject spin_project_coeff spinWeightVector)
open D4FluxActualSpinPlanePolynomialCharge (totalPlane2 plane_weight_add)
open D4FluxActualFockPlaneWeights (slotPlaneWeight)
open D4FluxRaritaHopfPolynomialProjection (nullTangent)
open D4FluxRaritaActualPolynomialOps (F)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open D4FluxEightCliffordChiralRealization (Ket)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

def shiftedVector (q:Fin 4→ℤ) (i:Axis):Fin 4→ℤ:=fun a=>q a-2*slotPlaneWeight a i

def vectorCartanMask (q:Fin 4→ℤ) (w:Axis→F):Axis→F:=
  fun i=>spinProject (shiftedVector q i) (w i)

theorem normal_slot_four_weight (c:Bool) (s:Ket) (i:Axis) (e:Axis→₀ℕ) (H:e i≠0) (q:Fin 4→ℤ):
    spinWeightVector c s (e-Finsupp.single i 1)=shiftedVector q i↔spinWeightVector c s e=q:=by
  have E:(e-Finsupp.single i 1)+Finsupp.single i 1=e:=Finsupp.sub_add_single_one_cancel H
  have A(a:Fin 4):spinWeightVector c s e a=spinWeightVector c s (e-Finsupp.single i 1) a+2*slotPlaneWeight a i:=by
    unfold spinWeightVector totalPlane2
    conv_lhs=>rw [←E,plane_weight_add]
    ring
  constructor
  · intro W
    funext a
    rw [A,congrFun W a]
    unfold shiftedVector
    ring
  · intro W
    funext a
    have U:=congrFun W a
    rw [A] at U
    unfold shiftedVector
    omega

theorem actual_null_tangency_Cartan_project (q:Fin 4→ℤ) (w:Axis→F):
    nullTangent (vectorCartanMask q w)=spinProject q (nullTangent w):=by
  classical
  funext c s
  ext e
  simp only [spin_project_coeff,nullTangent,MvPolynomial.coeff_sum,coeff_X_mul']
  rw [show (if spinWeightVector c s e=q then ∑i:Axis,if i∈e.support then
      (w i c s).coeff (e-Finsupp.single i 1) else 0 else 0)=
      ∑i:Axis,if spinWeightVector c s e=q then
        (if i∈e.support then (w i c s).coeff (e-Finsupp.single i 1) else 0) else 0 by
    by_cases H:spinWeightVector c s e=q <;>simp [H]]
  apply Finset.sum_congr rfl
  intro i _
  by_cases H:i∈e.support
  · simp only [H,if_true,vectorCartanMask,spin_project_coeff]
    simp only [normal_slot_four_weight c s i e (Finsupp.mem_support_iff.mp H) q]
  · simp [H]

end D4FluxActualCartanVectorNullTangency
#print axioms AdS4CFT3.D4FluxActualCartanVectorNullTangency.actual_null_tangency_Cartan_project
