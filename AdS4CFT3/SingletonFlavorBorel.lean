import AdS4CFT3.SingletonFlavorRoots
import AdS4CFT3.SingletonOspCertified
/-! Exact realization of all six positive SU(4) roots as complex
linear combinations of *real geometric so(6) generators*. Their
primitive tensor action kills the displayed (p,q) highest vector. -/
noncomputable section
namespace AdS4CFT3.SingletonFlavorBorel
open SingletonKets SingletonBosons SingletonFermions SingletonRealization SingletonParity
open SingletonTensorStates SingletonGeometric SingletonFlavorRoots SingletonOspCertified
open GradedKetModel KetTensor GravitinoClifford Orthosymplectic InternalKillingBracket FlavorCartans
set_option backward.isDefEq.respectTransparency false
variable {I J:Type*} [DecidableEq I] [DecidableEq J]

def biv (a b:Axis):Internal Axis×RMat:=(Matrix.single a b (1:ℝ)-Matrix.single b a (1:ℝ),0)
theorem biv_skew (a b:Axis) : (biv a b).1.transpose= -(biv a b).1 := by simp [biv,Matrix.transpose_sub,Matrix.transpose_single]
def plane (M:Model Axis I) (a b:Axis):Op I:=(2*Complex.I) • M.even (biv a b)
private theorem normalize {T:Type*} [Ring T] [Algebra ℂ T] (x y:T) (ne:y*x= -(x*y)) :
    (2*Complex.I) • ((-Complex.I/4) • (x*y-y*x))=x*y := by
  rw [ne,sub_neg_eq_add,←two_smul ℂ,smul_smul,smul_smul]
  have e:(2*Complex.I)*(-Complex.I/4)*2=1:=by ring_nf;simp [Complex.I_sq]
  rw [e,one_smul]

theorem plane_fock (a b:Axis) (ne:a≠b) : plane graded a b=ferm a*ferm b := by
  change (2*Complex.I) • ((-Complex.I/4) • OscillatorAction.weighted (fun x y=>ferm x*ferm y) (Matrix.single a b 1-Matrix.single b a 1)+
    (1/2:ℂ) • OscillatorAction.weighted (fun i j=>SingletonQuadratures.u (F:=S) i*SingletonQuadratures.u j) ((0:RMat)*AdSSymplectic.Ω))=_
  simp only [Matrix.zero_mul,map_zero,smul_zero,add_zero,map_sub,OscillatorAction.weighted_single,one_smul]
  exact @normalize Operator _ _ (ferm a) (ferm b) (SingletonFermions.anti _ _ (Ne.symm ne))

def quad {T:Type*} [AddCommGroup T] [Module ℂ T] (f:Axis→Axis→T) (a b:A) (t:ℂ):T:=
  (1/4:ℂ) • (f (a,false) (b,false)+t • f (a,false) (b,true)+Complex.I • f (a,true) (b,false)+
    (Complex.I*t) • f (a,true) (b,true))
def onModel (M:Model Axis I) (i j:Fin 4) : Op I:=(orient i j:ℂ) • quad (plane M) (chart i j).1 (chart i j).2.1 (icoeff (chart i j).2.2)
private theorem expand {T:Type*} [Ring T] [Algebra ℂ T] (x y z w:T) (t:ℂ) :
    ((1/2:ℂ) • (x+Complex.I • y))*((1/2:ℂ) • (z+t • w))=
      (1/4:ℂ) • (x*z+t • (x*w)+Complex.I • (y*z)+(Complex.I*t) • (y*w)) := by
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,show (1/2:ℂ)*(1/2)=1/4 by norm_num]
  congr 1;simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_add,smul_smul,mul_comm t Complex.I];abel
private theorem apart : ∀ i j:Fin 4,i<j→(chart i j).1≠(chart i j).2.1:=by decide
theorem actual (i j:Fin 4) (h:i<j): onModel graded i j=root i j := by
  have e (r s:Bool) : plane graded ((chart i j).1,r) ((chart i j).2.1,s)=
      ferm ((chart i j).1,r)*ferm ((chart i j).2.1,s):=plane_fock _ _ (fun he=>apart i j h (congrArg Prod.fst he))
  unfold onModel root quad;rw [e,e,e,e];congr 1;exact (@expand Operator _ _ _ _ _ _ _).symm

def left {I:Type*} (J:Type*) : Op I→ₗ[ℂ]Op (I×J) where
  toFun X:=both X 1
  map_add':=fun _ _=>add_l _ _ _
  map_smul':=fun _ _=>smul_l _ _ _
def right (I:Type*) {J:Type*} : Op J→ₗ[ℂ]Op (I×J) where
  toFun X:=both 1 X
  map_add':=fun _ _=>add_r _ _ _
  map_smul':=fun _ _=>smul_r _ _ _

theorem plane_coprod (A:Model Axis I) (B:Model Axis J) (x y:Axis) :
    plane (product A B) x y=left J (plane A x y)+right I (plane B x y) := by
  unfold plane;rw [map_smul,map_smul,←smul_add];rfl
theorem quad_map {T U:Type*} [AddCommGroup T] [Module ℂ T] [AddCommGroup U] [Module ℂ U]
    (L:T→ₗ[ℂ]U) (f:Axis→Axis→T) (a b:A) (t:ℂ) : L (quad f a b t)=quad (fun x y=>L (f x y)) a b t := by
  simp [quad]
theorem quad_add {T:Type*} [AddCommGroup T] [Module ℂ T] (f g:Axis→Axis→T) (a b:A) (t:ℂ) :
    quad (fun x y=>f x y+g x y) a b t=quad f a b t+quad g a b t := by simp only [quad,smul_add];abel

theorem primitive (A:Model Axis I) (B:Model Axis J) (i j:Fin 4) :
    onModel (product A B) i j=left J (onModel A i j)+right I (onModel B i j) := by
  have pp:plane (product A B)=(fun x y=>left J (plane A x y)+right I (plane B x y)):=by funext x y;exact plane_coprod _ _ _ _
  unfold onModel;rw [pp,map_smul,map_smul];simp only [quad,map_smul,map_add,smul_add];abel

theorem word_highest (xs:List Bool) (i j:Fin 4) (h:i<j) : onModel (composite xs) i j (ket (idx xs))=0 := by
  induction xs with
  | nil=>change onModel trivial i j (ket ())=0;simp [onModel,quad,plane,SingletonTensorStates.trivial]
  | cons b xs ih=>
    change onModel (product graded (composite xs)) i j (ket ((0,0,component b),idx xs))=0
    rw [primitive,actual i j h,LinearMap.add_apply,←pure_ket]
    change both (root i j) (1:Op (Labels xs)) (pure _ _)+both (1:Op (L S)) (onModel (composite xs) i j) (pure _ _)=_
    rw [both_pure,both_pure,Module.End.one_apply,Module.End.one_apply,ground_highest i j h b,ih,pure_zero_l,pure_zero_r,zero_add]

def bulkPlane (k:ℕ) (a b:Axis):Internal (Label k 0)×RMat:=((B k).transpose*(biv a b).1*B k,0)
theorem bulk_skew (k:ℕ) (a b:Axis) : (bulkPlane k a b).1.transpose= -(bulkPlane k a b).1:=by
  simp only [bulkPlane,Matrix.transpose_mul,Matrix.transpose_transpose,biv_skew,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]
theorem so_pullback (k:ℕ) (a b:Axis) : ev k (bulkPlane k a b)=biv a b := by
  apply Prod.ext
  · change B k*((B k).transpose*(biv a b).1*B k)*(B k).transpose=(biv a b).1
    calc _=(B k*(B k).transpose)*(biv a b).1*(B k*(B k).transpose):=by simp only [Matrix.mul_assoc]
         _=_:=by rw [BBt,Matrix.one_mul,Matrix.mul_one]
  · rfl

def geometricRoot (k:ℕ) (M:Model (Label k 0) I) (i j:Fin 4) : Op I :=
  (orient i j:ℂ) • quad (fun a b=>(2*Complex.I) • M.even (bulkPlane k a b)) (chart i j).1 (chart i j).2.1 (icoeff (chart i j).2.2)
theorem root_pullback (k:ℕ) (hk:2<k) (M:Model Axis I) (i j:Fin 4) :
    geometricRoot k (geometric k hk M) i j=onModel M i j := by
  have hv (a b:Axis) : (geometric k hk M).even (bulkPlane k a b)=M.even (biv a b):=by change M.even (ev k (bulkPlane k a b))=_;rw [so_pullback]
  simp [geometricRoot,onModel,quad,plane,hv]

/-- Simultaneous highest-weight condition on the independently defined
boundary ket and bulk biform, for all six positive A3 roots. The left
side is built from the actual geometric so(6) even generators. -/
theorem highest_on_both (k p q:ℕ) (hk:2<k) (i j:Fin 4) (h:i<j) :
    geometricRoot k (geometric k hk (composite (word p q))) i j (ket (idx (word p q)))=0 ∧
    ProtectedHarmonic.raiseOp i j (ProtectedHarmonic.primary p q)=0 :=
  ⟨by rw [root_pullback,word_highest _ _ _ h],ProtectedHarmonic.highest _ _ _ _ h⟩

end AdS4CFT3.SingletonFlavorBorel
#print axioms AdS4CFT3.SingletonFlavorBorel.highest_on_both
