import AdS4CFT3.D4FluxActualFormCartanGenerator
import AdS4CFT3.D4FluxActualNullFormBasisCharge
import AdS4CFT3.D4FluxActualScalarPlaneRotation

/-! # Independent exterior and polynomial null creation carries one plane weight

Use the original real rotation/creation covariance for a
single plane, not its sum. The genuine complex null
coordinate and exterior creation operators acquire the
weight ±1 only in their own plane, and commute with the
three other generators. This is the exact local
four-Cartan representation on original polynomial
exterior forms.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFormCartanNullCreation
open D4FluxActualFormCartanGenerator (planeGenerator planeCharge plane_charge_mem)
open D4FluxAmbientFormOscillator (Axis End)
open D4FluxAmbientFormRotationCovariance (totalRot vectorLaw rot_x rot_w)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxActualFormHopfGenerator (firstAxis secondAxis)
open D4FluxActualHopfNullFormCreation
  (even_inj odd_inj even_ne_odd nullOp null_apply polarity phase_square)
open D4FluxActualNullCoframeTransform (plane positive weight)
open D4FluxActualNullFormBasisCharge (weight_polarity)
open D4FluxActualScalarPlaneRotation (real_slot_weight)
open D4FluxActualFockPlaneWeights (slotPlaneWeight)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

theorem plane_primitive_even (F:Axis→End Form)
    (H:∀i j a T,totalRot actual i j (F a T)=F a (totalRot actual i j T)+vectorLaw F i j a T)
    (a b:Fin 4) (T:Form):
    planeGenerator a (F (firstAxis b) T)=F (firstAxis b) (planeGenerator a T)-
      if b=a then F (secondAxis b) T else 0:=by
  unfold planeGenerator
  rw [H,vectorLaw]
  by_cases E:b=a
  · subst b;simp [even_ne_odd,sub_eq_add_neg]
  · have W:firstAxis b≠firstAxis a:=fun V=>E (even_inj V)
    simp [even_ne_odd,W,Ne.symm W,E]

theorem plane_primitive_odd (F:Axis→End Form)
    (H:∀i j a T,totalRot actual i j (F a T)=F a (totalRot actual i j T)+vectorLaw F i j a T)
    (a b:Fin 4) (T:Form):
    planeGenerator a (F (secondAxis b) T)=F (secondAxis b) (planeGenerator a T)+
      if b=a then F (firstAxis b) T else 0:=by
  unfold planeGenerator
  rw [H,vectorLaw]
  by_cases E:b=a
  · subst b;simp [even_ne_odd,(even_ne_odd a a).symm]
  · have W:secondAxis b≠secondAxis a:=fun V=>E (odd_inj V)
    simp [even_ne_odd,(even_ne_odd a b).symm,W,Ne.symm W,E]

theorem own_null_plane (F:Axis→End Form)
    (H:∀i j a T,totalRot actual i j (F a T)=F a (totalRot actual i j T)+vectorLaw F i j a T)
    (a:Fin 4) (b:Bool) (T:Form):
    planeGenerator a (nullOp F a b T)=nullOp F a b (planeGenerator a T)+
      (Complex.I*(polarity b:ℂ)) • nullOp F a b T:=by
  simp only [null_apply,map_add,map_smul,plane_primitive_even F H,plane_primitive_odd F H,if_pos rfl,smul_add,smul_smul]
  rw [←pow_two,phase_square]
  module

theorem other_null_plane (F:Axis→End Form)
    (H:∀i j a T,totalRot actual i j (F a T)=F a (totalRot actual i j T)+vectorLaw F i j a T)
    (a b:Fin 4) (E:b≠a) (s:Bool) (T:Form):
    planeGenerator a (nullOp F b s T)=nullOp F b s (planeGenerator a T):=by
  simp only [null_apply,map_add,map_smul,plane_primitive_even F H,plane_primitive_odd F H,if_neg E,sub_zero,add_zero]

theorem individual_null_charge (F:Axis→End Form)
    (H:∀i j a T,totalRot actual i j (F a T)=F a (totalRot actual i j T)+vectorLaw F i j a T)
    (a:Fin 4) (i:Axis) {q:ℤ} {T:Form} (Q:T∈planeCharge a q):
    nullOp F (plane i) (positive i) T∈planeCharge a (q+slotPlaneWeight a i):=by
  apply (plane_charge_mem _ _ _).mpr
  rw [real_slot_weight]
  by_cases E:plane i=a
  · rw [if_pos E,E,own_null_plane F H,(plane_charge_mem _ _ _).mp Q,map_smul,
      ←add_smul,Int.cast_add,mul_add,weight_polarity]
  · rw [if_neg E,add_zero,other_null_plane F H a (plane i) E,
      (plane_charge_mem _ _ _).mp Q,map_smul]

theorem coordinate_plane_charge (a:Fin 4) (i:Axis) {q:ℤ} {T:Form} (Q:T∈planeCharge a q):
    nullOp actual.x (plane i) (positive i) T∈planeCharge a (q+slotPlaneWeight a i):=
  individual_null_charge actual.x (rot_x actual) a i Q

theorem exterior_plane_charge (a:Fin 4) (i:Axis) {q:ℤ} {T:Form} (Q:T∈planeCharge a q):
    nullOp actual.w (plane i) (positive i) T∈planeCharge a (q+slotPlaneWeight a i):=
  individual_null_charge actual.w (rot_w actual) a i Q

end D4FluxActualFormCartanNullCreation
#print axioms AdS4CFT3.D4FluxActualFormCartanNullCreation.coordinate_plane_charge
#print axioms AdS4CFT3.D4FluxActualFormCartanNullCreation.exterior_plane_charge
