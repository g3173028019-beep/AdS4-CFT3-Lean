import AdS4CFT3.D4FluxActualOneFormNullExpansion
import AdS4CFT3.D4FluxActualVectorCartanSlotHopfCharacter

/-! # Genuine original one-form total Hopf character

The actual vector-to-exterior null expansion and actual
shifted scalar slot Hopf charges are already verified.
The actual polynomial exterior Hopf pullback rotates
each literal null covector by its own slot weight.
Hence every genuine term carries the same exact total
integer four-weight charge in the original one-form.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualOneFormCartanTotalHopf
open D4FluxActualOneFormNullExpansion (actual_vectorForm_null)
open D4FluxActualVectorCartanSlotHopfCharacter (actual_vector_slot_Hopf)
open D4FluxActualVectorSpinCoexactBridge (vectorForm)
open D4FluxActualTensorCartanVectorAction (vectorPlaneTurn)
open D4FluxActualTensorPolynomialTT (VecField)
open D4FluxActualTensorNullCoordinates (VRead)
open D4FluxActualNullFormBasisCharge (covector)
open D4FluxActualFormHopfPullback (polyRotate exteriorRotate exteriorRotate_covector pullback circle_pullback)
open D4FluxActualFormCircleCharacter (circle phase phase_add_charge)
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000

theorem actual_oneForm_total_Hopf {q:Fin 4→ℤ} {v:VecField}
    (E:∀a:Fin 4,∀t:ℝ,vectorPlaneTurn a t v=phase (q a) t • v) (t:ℝ):
    circle t (vectorForm v)=phase (∑a:Fin 4,q a) t • vectorForm v:=by
  rw [actual_vectorForm_null,circle_pullback,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pullback,TensorProduct.map_tmul]
  change polyRotate t (VRead v i)⊗ₜ[ℂ]exteriorRotate t (covector i)=_
  rw [actual_vector_slot_Hopf E i t,exteriorRotate_covector,←TensorProduct.smul_tmul',
    TensorProduct.tmul_smul,smul_smul,←phase_add_charge]
  congr 2
  ring

end D4FluxActualOneFormCartanTotalHopf
#print axioms AdS4CFT3.D4FluxActualOneFormCartanTotalHopf.actual_oneForm_total_Hopf
