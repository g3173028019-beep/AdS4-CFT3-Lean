import AdS4CFT3.D4FluxAmbientFormOscillator
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! # Actual ambient polynomial differential form realization

Use the zero-quadratic Clifford algebra, i.e. the exterior algebra
on the eight covectors, tensored with the true MvPolynomial ring
of complex coefficients. Exterior multiplication and interior
contraction act on the exterior factor; multiplication by x_i and
the genuine pderiv act on the polynomial factor. The Weyl and CAR
identities of the ambient form oscillator are verified on this
actual tensor product, not assumed for a symbolic form space. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualAmbientExteriorForms
open D4FluxAmbientFormOscillator (Axis Ops End)
open MvPolynomial TensorProduct
open scoped TensorProduct
abbrev P:=MvPolynomial Axis ℂ
abbrev Cov:=Axis→ℂ
def zeroQ:QuadraticForm ℂ Cov:=0
abbrev A:=CliffordAlgebra zeroQ
abbrev Form:=P⊗[ℂ]A

def basis (i:Axis):Cov:=Pi.single i 1
def cov (i:Axis):A:=CliffordAlgebra.ι zeroQ (basis i)
def xP (i:Axis):End P where
  toFun f:=X i*f
  map_add' f g:=mul_add _ _ _
  map_smul' r f:=by simp [MvPolynomial.smul_eq_C_mul];ring
def pP (i:Axis):End P:=(pderiv i).toLinearMap
def wA (i:Axis):End A where
  toFun a:=cov i*a
  map_add' a b:=mul_add _ _ _
  map_smul' r a:=by rw [mul_smul_comm];rfl
def cA (i:Axis):End A:=CliffordAlgebra.contractLeft (Q:=zeroQ) (LinearMap.proj i)

theorem xP_apply (i:Axis) (f:P):xP i f=X i*f:=rfl
theorem pP_apply (i:Axis) (f:P):pP i f=pderiv i f:=rfl
theorem wA_apply (i:Axis) (a:A):wA i a=cov i*a:=rfl
theorem pxP (i j:Axis) (f:P):pP i (xP j f)=(if i=j then f else 0)+xP j (pP i f):=by
  by_cases H:i=j
  · subst j;simp [pP_apply,xP_apply,pderiv_mul,add_comm]
  · simp [pP_apply,xP_apply,pderiv_mul,pderiv_X_of_ne (Ne.symm H),H]
theorem ppP (i j:Axis) (f:P):pP i (pP j f)=pP j (pP i f):=pderiv_comm i j f
theorem xxP (i j:Axis) (f:P):xP i (xP j f)=xP j (xP i f):=by simp [xP_apply,mul_left_comm]
theorem wwA (i j:Axis) (a:A):wA i (wA j a)+wA j (wA i a)=0:=by
  have H:=CliffordAlgebra.ι_mul_ι_add_swap (Q:=zeroQ) (basis i) (basis j)
  have Q:QuadraticMap.polar zeroQ (basis i) (basis j)=0:=by simp [QuadraticMap.polar,zeroQ]
  rw [Q,map_zero] at H
  simp only [wA_apply,←mul_assoc,←add_mul,cov,H,zero_mul]
theorem ccA (i j:Axis) (a:A):cA i (cA j a)+cA j (cA i a)=0:=by
  unfold cA
  rw [CliffordAlgebra.contractLeft_comm,neg_add_cancel]
theorem cwA (i j:Axis) (a:A):cA i (wA j a)+wA j (cA i a)=if i=j then a else 0:=by
  simp only [cA,wA_apply,cov,CliffordAlgebra.contractLeft_ι_mul,sub_add_cancel,LinearMap.proj_apply,basis]
  by_cases H:i=j
  · subst j;simp
  · rw [Pi.single_eq_of_ne H,zero_smul,if_neg H]

def left (f:End P):End Form:=TensorProduct.map f (LinearMap.id :End A)
def right (f:End A):End Form:=TensorProduct.map (LinearMap.id :End P) f
theorem left_tmul (f:End P) (u:P) (v:A):left f (u⊗ₜ[ℂ]v)=f u⊗ₜ[ℂ]v:=by simp [left]
theorem right_tmul (f:End A) (u:P) (v:A):right f (u⊗ₜ[ℂ]v)=u⊗ₜ[ℂ]f v:=by simp [right]
theorem left_comm_right (f:End P) (g:End A) (x:Form):
    left f (right g x)=right g (left f x):=by
  induction x using TensorProduct.induction_on with
  | zero=>simp
  | tmul p a=>simp [left_tmul,right_tmul]
  | add u v hu hv=>simp [map_add,hu,hv]

theorem left_comm (f g:End P) (h:∀p,f (g p)=g (f p)) (x:Form):
    left f (left g x)=left g (left f x):=by
  induction x using TensorProduct.induction_on with
  | zero=>simp
  | tmul p a=>simp [left_tmul,h]
  | add u v hu hv=>simp [map_add,hu,hv]
theorem right_anti (f g:End A) (h:∀a,f (g a)+g (f a)=0) (x:Form):
    right f (right g x)+right g (right f x)=0:=by
  induction x using TensorProduct.induction_on with
  | zero=>simp
  | tmul p a=>simp only [right_tmul,←TensorProduct.tmul_add,h,TensorProduct.tmul_zero]
  | add u v hu hv=>
    simp only [map_add]
    rw [add_add_add_comm,hu,hv,add_zero]
theorem right_cross (f g:End A) (i j:Axis) (h:∀a,f (g a)+g (f a)=if i=j then a else 0) (x:Form):
    right f (right g x)+right g (right f x)=if i=j then x else 0:=by
  induction x using TensorProduct.induction_on with
  | zero=>simp
  | tmul p a=>
    simp only [right_tmul,←TensorProduct.tmul_add,h]
    split_ifs <;>simp
  | add u v hu hv=>
    simp only [map_add]
    rw [add_add_add_comm,hu,hv]
    split_ifs <;>simp
theorem left_weyl (i j:Axis) (x:Form):
    left (pP i) (left (xP j) x)=(if i=j then x else 0)+left (xP j) (left (pP i) x):=by
  induction x using TensorProduct.induction_on with
  | zero=>simp
  | tmul p a=>
    simp only [left_tmul,pxP,TensorProduct.add_tmul]
    split_ifs <;>simp
  | add u v hu hv=>
    simp only [map_add,hu,hv]
    split_ifs <;>abel

def actual:Ops Form where
  x:=fun i=>left (xP i)
  p:=fun i=>left (pP i)
  w:=fun i=>right (wA i)
  c:=fun i=>right (cA i)
  px:=left_weyl
  pp i j:=left_comm _ _ (ppP i j)
  xx i j:=left_comm _ _ (xxP i j)
  pw i j:=left_comm_right _ _
  pc i j:=left_comm_right _ _
  xw i j:=left_comm_right _ _
  xc i j:=left_comm_right _ _
  ww i j:=right_anti _ _ (wwA i j)
  cc i j:=right_anti _ _ (ccA i j)
  cw i j:=right_cross _ _ i j (cwA i j)
end D4FluxActualAmbientExteriorForms
#print axioms AdS4CFT3.D4FluxActualAmbientExteriorForms.actual
