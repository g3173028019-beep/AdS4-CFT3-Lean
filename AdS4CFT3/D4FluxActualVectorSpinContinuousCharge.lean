import AdS4CFT3.D4FluxActualSpinContinuousSpectrumCharge
import AdS4CFT3.D4FluxActualSpinVectorSlotCoordinates

/-! # True continuous total vector-spinor charge in the actual null coframe

Read the true vector coframe slots, retaining each slot's actual
weight in addition to the independent Fock phase. Each slot
must carry the corresponding **continuous** ordinary spin charge.
Using the checked exact finite geometric deck character in every
cyclic order, this character is necessary and sufficient for the
physical field to carry that total character at every deck order.
The explicit full-circle sphere-field bridge is separate.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualVectorSpinContinuousCharge
open D4FluxActualSpinContinuousSpectrumCharge (totalCharged charge_implies_all_deck all_deck_implies_charge)
open D4FluxActualSpinVectorSlotCoordinates (readSlots physicalVectorSelected vector_selected_iff)
open D4FluxActualNullCoframeTransform (weight)
open D4FluxRaritaActualPolynomialOps (F)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000

def vectorCharged (q:ℤ) (w:Axis→F):Prop:=
  ∀i:Axis,totalCharged (q-weight i) (readSlots w i)

theorem vector_charge_iff (q:ℤ) (w:Axis→F):
    vectorCharged q w↔∀i:Axis,totalCharged (q-weight i) (readSlots w i):=Iff.rfl

theorem all_deck_iff (q:ℤ) (w:Axis→F):
    vectorCharged q w↔∀k:ℕ,0<k→physicalVectorSelected k q w:=by
  constructor
  · intro H k hk
    apply (vector_selected_iff k q w).mpr
    intro i
    exact charge_implies_all_deck (H i) k hk
  · intro H i
    apply all_deck_implies_charge
    intro k hk
    exact (vector_selected_iff k q w).mp (H k hk) i

end D4FluxActualVectorSpinContinuousCharge
#print axioms AdS4CFT3.D4FluxActualVectorSpinContinuousCharge.all_deck_iff
