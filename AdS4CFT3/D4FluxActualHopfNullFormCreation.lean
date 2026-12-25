import AdS4CFT3.D4FluxActualFormHopfGenerator

/-! # Genuine null Cartesian and exterior creation carry one Hopf unit

Each simultaneous rotation plane sends x_even to −x_odd and
x_odd to x_even, and acts identically on its covectors. Hence
the actual complex null coordinate multiplication and null
exterior multiplication x_even±i x_odd and e_even±i e_odd
both raise/lower the integer Hopf charge by one. This is
the precise infinitesimal character convention used for
charged polynomial p-forms, prior to geometric lens descent. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualHopfNullFormCreation
open D4FluxAmbientFormOscillator (Axis End)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxAmbientFormRotationCovariance (totalRot vectorLaw rot_x rot_w)
open D4FluxActualFormHopfGenerator (firstAxis secondAxis generator charge charge_mem)

theorem even_inj:Function.Injective firstAxis:=by
  intro a b E
  apply Fin.ext
  have H:=congrArg Fin.val E
  change 2*a.1=2*b.1 at H
  omega
theorem odd_inj:Function.Injective secondAxis:=by
  intro a b E
  apply Fin.ext
  have H:=congrArg Fin.val E
  change 2*a.1+1=2*b.1+1 at H
  omega
theorem even_ne_odd (a b:Fin 4):firstAxis a≠secondAxis b:=by
  intro E
  have H:=congrArg Fin.val E
  change 2*a.1=2*b.1+1 at H
  omega

theorem sum_even (F:Axis→End Form) (a:Fin 4) (T:Form):
    (∑b:Fin 4,vectorLaw F (firstAxis b) (secondAxis b) (firstAxis a) T)= -F (secondAxis a) T:=by
  simp only [vectorLaw,Finset.sum_sub_distrib,if_neg (even_ne_odd _ _),Finset.sum_const_zero,zero_sub]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    rw [if_neg (fun E=>hb (even_inj E.symm)),neg_zero]
  · simp
theorem sum_odd (F:Axis→End Form) (a:Fin 4) (T:Form):
    (∑b:Fin 4,vectorLaw F (firstAxis b) (secondAxis b) (secondAxis a) T)= F (firstAxis a) T:=by
  simp only [vectorLaw,Finset.sum_sub_distrib,if_neg (Ne.symm (even_ne_odd _ _)),Finset.sum_const_zero,sub_zero]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    rw [if_neg (fun E=>hb (odd_inj E.symm))]
  · simp

theorem hopf_primitive_even (F:Axis→End Form)
    (h:∀i j a T,totalRot actual i j (F a T)=F a (totalRot actual i j T)+vectorLaw F i j a T)
    (a:Fin 4) (T:Form):
    generator (F (firstAxis a) T)=F (firstAxis a) (generator T)-F (secondAxis a) T:=by
  simp only [generator,LinearMap.sum_apply,h,Finset.sum_add_distrib,←map_sum,sum_even,sub_eq_add_neg]
theorem hopf_primitive_odd (F:Axis→End Form)
    (h:∀i j a T,totalRot actual i j (F a T)=F a (totalRot actual i j T)+vectorLaw F i j a T)
    (a:Fin 4) (T:Form):
    generator (F (secondAxis a) T)=F (secondAxis a) (generator T)+F (firstAxis a) T:=by
  simp only [generator,LinearMap.sum_apply,h,Finset.sum_add_distrib,←map_sum,sum_odd]

def polarity (heavy:Bool):ℤ:=if heavy then 1 else -1
def nullOp (F:Axis→End Form) (a:Fin 4) (heavy:Bool):End Form:=
  F (firstAxis a)+(Complex.I*(polarity heavy:ℂ)) • F (secondAxis a)
theorem null_apply (F:Axis→End Form) (a:Fin 4) (heavy:Bool) (T:Form):
    nullOp F a heavy T=F (firstAxis a) T+(Complex.I*(polarity heavy:ℂ)) • F (secondAxis a) T:=rfl
theorem phase_square (heavy:Bool):(Complex.I*(polarity heavy:ℂ))^2= -1:=by
  cases heavy <;>norm_num [polarity,Complex.I_sq]
theorem hopf_null (F:Axis→End Form)
    (h:∀i j a T,totalRot actual i j (F a T)=F a (totalRot actual i j T)+vectorLaw F i j a T)
    (a:Fin 4) (heavy:Bool) (T:Form):
    generator (nullOp F a heavy T)=nullOp F a heavy (generator T)+
      (Complex.I*(polarity heavy:ℂ)) • nullOp F a heavy T:=by
  simp only [null_apply,map_add,map_smul,hopf_primitive_even F h,hopf_primitive_odd F h,smul_add,smul_smul]
  rw [←pow_two,phase_square]
  module
theorem null_charge (F:Axis→End Form)
    (h:∀i j a T,totalRot actual i j (F a T)=F a (totalRot actual i j T)+vectorLaw F i j a T)
    (a:Fin 4) (heavy:Bool) {q:ℤ} {T:Form} (hq:T∈charge q):
    nullOp F a heavy T∈charge (q+polarity heavy):=by
  apply (charge_mem _ _).mpr
  rw [hopf_null F h,((charge_mem _ _).mp hq),map_smul,←add_smul,Int.cast_add,mul_add]
theorem null_coordinate_charge (a:Fin 4) (heavy:Bool) {q:ℤ} {T:Form} (hq:T∈charge q):
    nullOp actual.x a heavy T∈charge (q+polarity heavy):=
  null_charge actual.x (rot_x actual) a heavy hq
theorem null_covector_charge (a:Fin 4) (heavy:Bool) {q:ℤ} {T:Form} (hq:T∈charge q):
    nullOp actual.w a heavy T∈charge (q+polarity heavy):=
  null_charge actual.w (rot_w actual) a heavy hq
end D4FluxActualHopfNullFormCreation
#print axioms AdS4CFT3.D4FluxActualHopfNullFormCreation.null_coordinate_charge
#print axioms AdS4CFT3.D4FluxActualHopfNullFormCreation.null_covector_charge
