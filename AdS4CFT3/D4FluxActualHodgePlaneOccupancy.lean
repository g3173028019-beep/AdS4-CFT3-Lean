import AdS4CFT3.D4FluxActualChargedHodgeShellTrace

/-! # True null exterior Hodge diagonal vanishes off one-per-plane occupancy

The exterior number in an individual complex plane is the
sum of its two Cartesian creation-contraction operators.
Its true commutator with a null creation counts exactly one
slot in that plane. Thus every null tensor basis coefficient
has the actual integer occupancy of that plane. Hodge on
middle forms complements each plane occupancy, by the
actual CAR and Hodge pair identity. A diagonal Hodge matrix
entry can be nonzero only when every plane occupancy is one.
This is the key exact trace selection underlying the signed
Hopf charge difference, not a guessed representation weight. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualHodgePlaneOccupancy
open D4FluxAmbientFormOscillator (Axis End degree)
open D4FluxActualAmbientExteriorForms (Form actual P A right_tmul wA_apply cA)
open D4FluxActualAmbientHodgeStar (S hodge)
open D4FluxActualFormHopfGenerator (star_ext_pair)
open D4FluxActualNullCoframeTransform (evenAxis oddAxis plane nullTensorBasis nullTensor_apply
  nullExbasis positive weight)
open D4FluxActualNullFormBasisCharge (covector null_exterior_word null_covector_apply)
open D4FluxActualHopfNullFormCreation (nullOp null_apply)
open D4FluxActualNullFormGradedShell (Index null_degree_basis diagCoeff)
open D4FluxActualChargedHodgeShellTrace (exteriorDiagonal null_tensor_diagonal)
open scoped TensorProduct

def localNumber (i:Axis):End Form:=(actual.w i).comp (actual.c i)
def planeNumber (a:Fin 4):End Form:=localNumber (evenAxis a)+localNumber (oddAxis a)
theorem localNumber_apply (i:Axis) (T:Form):localNumber i T=actual.w i (actual.c i T):=rfl
theorem local_number_w (i j:Axis) (T:Form):
    localNumber i (actual.w j T)=actual.w j (localNumber i T)+(if i=j then actual.w j T else 0):=by
  have CW:actual.c i (actual.w j T)=(if i=j then T else 0)-actual.w j (actual.c i T):=
    eq_sub_of_add_eq (actual.cw i j T)
  have WW:actual.w i (actual.w j (actual.c i T))= -actual.w j (actual.w i (actual.c i T)):=
    eq_neg_iff_add_eq_zero.mpr (actual.ww i j (actual.c i T))
  rw [localNumber_apply,CW,map_sub,WW,localNumber_apply]
  by_cases E:i=j
  · subst j;simp [add_comm]
  · simp [E]
theorem plane_pair (a:Fin 4) (i:Axis):
    (evenAxis a=i∨oddAxis a=i)↔plane i=a:=by revert a i;decide
theorem plane_distinct (a:Fin 4):evenAxis a≠oddAxis a:=by intro E;have K:=congrArg Fin.val E;change 2*a.val=2*a.val+1 at K;omega
theorem plane_number_w (a:Fin 4) (i:Axis) (T:Form):
    planeNumber a (actual.w i T)=actual.w i (planeNumber a T)+(if plane i=a then actual.w i T else 0):=by
  simp only [planeNumber,LinearMap.add_apply,local_number_w,map_add]
  by_cases H:evenAxis a=i
  · have P:plane i=a:=(plane_pair _ _).mp (Or.inl H)
    have Q:oddAxis a≠i:=fun E=>plane_distinct a (H.trans E.symm)
    simp [H,P,Q]
    abel
  · by_cases Q:oddAxis a=i
    · have P:plane i=a:=(plane_pair _ _).mp (Or.inr Q)
      simp [H,Q,P]
      abel
    · have P:plane i≠a:=fun E=>(plane_pair _ _).mpr E |>.elim H Q
      simp [H,Q,P]
theorem plane_number_null (a:Fin 4) (i:Axis) (T:Form):
    planeNumber a (nullOp actual.w (plane i) (positive i) T)=
      nullOp actual.w (plane i) (positive i) (planeNumber a T)+
        (if plane i=a then nullOp actual.w (plane i) (positive i) T else 0):=by
  rw [null_apply,null_apply]
  simp only [map_add,map_smul,plane_number_w,
    ←D4FluxActualNullFormBasisCharge.axes_even,←D4FluxActualNullFormBasisCharge.axes_odd,
    D4FluxActualNullCoframeTransform.plane_even,D4FluxActualNullCoframeTransform.plane_odd]
  split_ifs <;>simp [smul_add,null_apply] <;>abel

def wordOccupancy (a:Fin 4) (l:List Axis):ℕ:=(l.map fun i=>if plane i=a then 1 else 0).sum
def occupancy (a:Fin 4) (s:S):ℕ:=∑i∈s,if plane i=a then 1 else 0
theorem word_occupancy (a:Fin 4) (s:S):wordOccupancy a (s.sort (·≤·))=occupancy a s:=by
  induction s using Finset.induction_on_min with
  | empty=>simp [wordOccupancy,occupancy]
  | insert i s h IH=>
    have H:i∉s:=fun hi=>lt_irrefl i (h _ hi)
    rw [wordOccupancy,Finset.sort_insert _ (fun j hj=>(h j hj).le) H,List.map_cons,List.sum_cons,
      occupancy,Finset.sum_insert H]
    change (if plane i=a then 1 else 0)+wordOccupancy a s.sort=(if plane i=a then 1 else 0)+occupancy a s
    rw [IH]
theorem plane_number_word (a:Fin 4) (p:P) (l:List Axis):
    planeNumber a (p⊗ₜ[ℂ](l.map covector).prod)=(wordOccupancy a l:ℂ) • (p⊗ₜ[ℂ](l.map covector).prod):=by
  induction l with
  | nil=>simp [planeNumber,localNumber_apply,actual,right_tmul,cA,CliffordAlgebra.contractLeft_one,wordOccupancy]
  | cons i l IH=>
    change planeNumber a (p⊗ₜ[ℂ](covector i*(l.map covector).prod))=_
    rw [←null_covector_apply,plane_number_null,IH,map_smul,null_covector_apply]
    simp only [wordOccupancy,List.map_cons,List.sum_cons,Nat.cast_add]
    by_cases H:plane i=a
    · simp [H,null_covector_apply,List.map_cons,add_smul]
      abel
    · simp [H,List.map_cons]
theorem plane_number_basis (a:Fin 4) (i:Index):
    planeNumber a (nullTensorBasis i)=(occupancy a i.2:ℂ) • nullTensorBasis i:=by
  rcases i with ⟨e,s⟩
  rw [nullTensor_apply,null_exterior_word,plane_number_word,word_occupancy]
theorem plane_coeff (a:Fin 4) (T:Form) (i:Index):
    nullTensorBasis.repr (planeNumber a T) i=(occupancy a i.2:ℂ)*nullTensorBasis.repr T i:=
  diagCoeff _ _ (plane_number_basis a) T i
theorem hodge_plane_number (a:Fin 4) {T:Form} (hd:degree actual T=(4:ℂ) • T):
    hodge (planeNumber a T)=(2:ℂ) • hodge T-planeNumber a (hodge T):=by
  simp only [planeNumber,LinearMap.add_apply,localNumber_apply,map_add,star_ext_pair _ _ hd]
  have E:=actual.cw (evenAxis a) (evenAxis a) (hodge T)
  have F:=actual.cw (oddAxis a) (oddAxis a) (hodge T)
  simp only [if_pos rfl,ite_true] at E F
  rw [eq_sub_of_add_eq E,eq_sub_of_add_eq F]
  module
theorem exteriorDiagonal_off_single (s:S) (hs:s.card=4) (a:Fin 4) (ha:occupancy a s≠1):
    exteriorDiagonal s=0:=by
  let i:Index:=(0,s)
  have hd:degree actual (nullTensorBasis i)=(4:ℂ) • nullTensorBasis i:=by
    rw [null_degree_basis,show i.2.card=4 from hs];norm_num
  have E:=hodge_plane_number a hd
  rw [plane_number_basis,map_smul] at E
  have K:=congrArg (fun x:Form=>nullTensorBasis.repr x i) E
  change nullTensorBasis.repr ((occupancy a i.2:ℂ) • hodge (nullTensorBasis i)) i=
    nullTensorBasis.repr ((2:ℂ) • hodge (nullTensorBasis i)-planeNumber a (hodge (nullTensorBasis i))) i at K
  rw [map_smul,map_sub,map_smul,Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.smul_apply,
    smul_eq_mul,smul_eq_mul,plane_coeff,null_tensor_diagonal] at K
  change (occupancy a s:ℂ)*exteriorDiagonal s=2*exteriorDiagonal s-(occupancy a s:ℂ)*exteriorDiagonal s at K
  have Z:(2*((occupancy a s:ℂ)-1))*exteriorDiagonal s=0:=by linear_combination K
  exact (mul_eq_zero.mp Z).resolve_left (mul_ne_zero (by norm_num)
    (sub_ne_zero.mpr (by exact_mod_cast ha)))
end D4FluxActualHodgePlaneOccupancy
#print axioms AdS4CFT3.D4FluxActualHodgePlaneOccupancy.exteriorDiagonal_off_single
