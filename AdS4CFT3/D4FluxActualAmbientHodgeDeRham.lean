import AdS4CFT3.D4FluxActualExteriorGradeParity

/-! # Ambient polynomial Hodge intertwines the true differential

The actual exterior-basis operators lift to the MvPolynomial tensor
product. Genuine Euler degree is unchanged by Hodge, exterior
number is complemented, and parity is fixed on four-forms. The
true Hodge map interchanges exterior derivative and codifferential
there, with the orientation-dependent relative minus sign. Thus
closed+coclosed ambient homogeneous middle forms form a
Hodge-invariant space on which star²=1. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualAmbientHodgeDeRham
open D4FluxAmbientFormOscillator (Axis End compose_apply degree exterior codiff euler)
open D4FluxActualAmbientExteriorForms (A P Form actual left right left_tmul right_tmul left_comm_right wA cA xP pP)
open D4FluxActualAmbientHodgeStar (S exbasis hodge hodgeA comp_card complement)
open D4FluxActualExteriorGradeParity (numberA parityA partA part_sum part_number number_part parity_part
  hodge_number hodge_part_square hodge_wedge hodge_contract)
open scoped TensorProduct

def parity:End Form:=right parityA
def part (s:S):End Form:=right (partA s)
theorem degree_right (T:Form):degree actual T=right numberA T:=by
  induction T using TensorProduct.induction_on with
  | zero=>simp
  | tmul p a=>
    simp only [degree,compose_apply,actual,right_tmul,numberA,LinearMap.sum_apply,LinearMap.comp_apply,TensorProduct.tmul_sum]
  | add u v hu hv=>simp [map_add,hu,hv]
theorem part_decomp (T:Form):(∑s:S,part s T)=T:=by
  induction T using TensorProduct.induction_on with
  | zero=>simp
  | tmul p a=>
    simp only [part,right_tmul,←TensorProduct.tmul_sum,part_sum]
  | add u v hu hv=>simp [map_add,Finset.sum_add_distrib,hu,hv]
theorem part_degree (s:S) (T:Form):part s (degree actual T)=degree actual (part s T):=by
  rw [degree_right,degree_right]
  induction T using TensorProduct.induction_on with
  | zero=>simp
  | tmul p a=>simp [part,right_tmul,part_number]
  | add u v hu hv=>simp [map_add,hu,hv]
theorem degree_part (s:S) (T:Form):degree actual (part s T)=(s.card:ℂ) • part s T:=by
  rw [degree_right]
  induction T using TensorProduct.induction_on with
  | zero=>simp
  | tmul p a=>simp [part,right_tmul,number_part,TensorProduct.tmul_smul]
  | add u v hu hv=>simp [map_add,hu,hv,smul_add]
theorem part_wrong_grade {T:Form} {n:ℕ} (h:degree actual T=(n:ℂ) • T) {s:S} (hs:s.card≠n):
    part s T=0:=by
  have E:=part_degree s T
  rw [h,map_smul,degree_part] at E
  have Q:((s.card:ℂ)-(n:ℂ)) • part s T=0:=by
    calc
      _=(s.card:ℂ) • part s T-(n:ℂ) • part s T:=sub_smul _ _ _
      _=0:=by rw [←E,sub_self]
  exact (smul_eq_zero.mp Q).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hs))
theorem parity_part_tensor (s:S) (T:Form):parity (part s T)=(-1:ℂ)^s.card • part s T:=by
  induction T using TensorProduct.induction_on with
  | zero=>simp
  | tmul p a=>simp [parity,part,right_tmul,parity_part,TensorProduct.tmul_smul]
  | add u v hu hv=>simp [map_add,hu,hv,smul_add]
theorem parity_grade {n:ℕ} {T:Form} (h:degree actual T=(n:ℂ) • T):
    parity T=(-1:ℂ)^n • T:=by
  calc
    _=∑s:S,parity (part s T):=by rw [←map_sum,part_decomp]
    _=∑s:S,(-1:ℂ)^n • part s T:=by
      apply Finset.sum_congr rfl
      intro s _
      rw [parity_part_tensor]
      by_cases H:s.card=n
      · rw [H]
      · rw [part_wrong_grade h H,smul_zero,smul_zero]
    _=_:=by rw [←Finset.smul_sum,part_decomp]
theorem hodge_degree (T:Form):
    degree actual (hodge T)=(8:ℂ) • hodge T-hodge (degree actual T):=by
  rw [degree_right,degree_right]
  induction T using TensorProduct.induction_on with
  | zero=>simp
  | tmul p a=>
    simp only [D4FluxActualAmbientHodgeStar.hodge,right_tmul,hodge_number,TensorProduct.tmul_sub,TensorProduct.tmul_smul]
  | add u v hu hv=>
    simp only [map_add,hu,hv,smul_add]
    abel
theorem hodge_middle_grade {T:Form} (h:degree actual T=(4:ℂ) • T):
    degree actual (hodge T)=(4:ℂ) • hodge T:=by
  rw [hodge_degree,h,map_smul]
  calc
    _=((8:ℂ)-4) • hodge T:=(sub_smul _ _ _).symm
    _=_:=by norm_num
theorem hodge_part_tensor_square (s:S) (T:Form):
    hodge (hodge (part s T))=(-1:ℂ)^(s.card*(complement s).card) • part s T:=by
  induction T using TensorProduct.induction_on with
  | zero=>simp
  | tmul p a=>simp [D4FluxActualAmbientHodgeStar.hodge,part,right_tmul,hodge_part_square,TensorProduct.tmul_smul]
  | add u v hu hv=>simp [map_add,hu,hv,smul_add]
theorem hodge_middle_square {T:Form} (h:degree actual T=(4:ℂ) • T):hodge (hodge T)=T:=by
  have H:∀s:S,hodge (hodge (part s T))=part s T:=by
    intro s
    rw [hodge_part_tensor_square]
    by_cases E:s.card=4
    · have C:(complement s).card=4:=by have Q:=comp_card s;omega
      norm_num [E,C]
    · rw [part_wrong_grade h E,smul_zero]
  calc
    _=∑s:S,hodge (hodge (part s T)):=by rw [←map_sum,←map_sum,part_decomp]
    _=∑s:S,part s T:=Finset.sum_congr rfl (fun s _=>H s)
    _=_:=part_decomp T

theorem hodge_wedge_tensor (i:Axis) (T:Form):
    hodge (actual.w i T)=actual.c i (hodge (parity T)):=by
  induction T using TensorProduct.induction_on with
  | zero=>simp
  | tmul p a=>simp [D4FluxActualAmbientHodgeStar.hodge,actual,parity,right_tmul,hodge_wedge]
  | add u v hu hv=>simp [map_add,hu,hv]
theorem hodge_contract_tensor (i:Axis) (T:Form):
    hodge (actual.c i T)= -actual.w i (hodge (parity T)):=by
  induction T using TensorProduct.induction_on with
  | zero=>simp
  | tmul p a=>simp [D4FluxActualAmbientHodgeStar.hodge,actual,parity,right_tmul,hodge_contract,TensorProduct.tmul_neg]
  | add u v hu hv=>simp only [map_add,hu,hv,neg_add]
theorem hodge_derivative_commute (i:Axis) (T:Form):
    hodge (actual.p i T)=actual.p i (hodge T):=by
  exact (left_comm_right (pP i) hodgeA T).symm
theorem hodge_coordinate_commute (i:Axis) (T:Form):
    hodge (actual.x i T)=actual.x i (hodge T):=by
  exact (left_comm_right (xP i) hodgeA T).symm
theorem hodge_euler (T:Form):hodge (euler actual T)=euler actual (hodge T):=by
  simp only [euler,compose_apply,map_sum,hodge_coordinate_commute,hodge_derivative_commute]
theorem parity_derivative_commute (i:Axis) (T:Form):
    parity (actual.p i T)=actual.p i (parity T):=
  (left_comm_right (pP i) parityA T).symm
theorem hodge_d_middle {T:Form} (h:degree actual T=(4:ℂ) • T):
    hodge (exterior actual T)=codiff actual (hodge T):=by
  have E:parity T=T:=by
    have Q:=parity_grade (n:=4) h
    norm_num at Q
    exact Q
  simp only [exterior,codiff,compose_apply,map_sum,hodge_wedge_tensor,parity_derivative_commute,E,hodge_derivative_commute]
theorem hodge_c_middle {T:Form} (h:degree actual T=(4:ℂ) • T):
    hodge (codiff actual T)= -exterior actual (hodge T):=by
  have E:parity T=T:=by
    have Q:=parity_grade (n:=4) h
    norm_num at Q
    exact Q
  simp only [exterior,codiff,compose_apply,map_sum,hodge_contract_tensor,parity_derivative_commute,E,hodge_derivative_commute,map_neg,Finset.sum_neg_distrib]
end D4FluxActualAmbientHodgeDeRham
#print axioms AdS4CFT3.D4FluxActualAmbientHodgeDeRham.hodge_middle_square
#print axioms AdS4CFT3.D4FluxActualAmbientHodgeDeRham.hodge_d_middle
#print axioms AdS4CFT3.D4FluxActualAmbientHodgeDeRham.hodge_c_middle
