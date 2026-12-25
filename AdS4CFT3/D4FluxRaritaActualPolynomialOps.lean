import AdS4CFT3.D4FluxRaritaWeylCliffordAlgebra
import AdS4CFT3.D4FluxEightCliffordChiralRealization
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! # Actual polynomial Weyl–Clifford realization
The polynomial entries are indexed by the two chiralities and the
eight independent occupation configurations. Unlike merely supplying
an abstract algebra of symbols, this checks the product derivative,
commuting partial derivatives, and the true constant Clifford matrix
coefficients acting on MvPolynomial in eight ambient coordinates.
All later algebraic Fischer statements can be instantiated by this
specific realization. -/
noncomputable section
namespace AdS4CFT3.D4FluxRaritaActualPolynomialOps
open D4FluxRaritaWeylCliffordAlgebra (Axis Ops)
open D4FluxEightCliffordChiralRealization (Ket roots root_add phase flip total perm finite_square finite_anti)
open MvPolynomial
abbrev P:=MvPolynomial Axis ℂ
abbrev F:=Bool→Ket→P

def x (i:Axis):F→ₗ[ℂ] F where
  toFun f c b:=X i*f c b
  map_add' f g:=by funext c b;simp [mul_add]
  map_smul' r f:=by funext c b;simp [MvPolynomial.smul_eq_C_mul];ring
def dp (i:Axis):F→ₗ[ℂ] F where
  toFun f c b:=pderiv i (f c b)
  map_add' f g:=by funext c b;simp [map_add]
  map_smul' r f:=by funext c b;simp [MvPolynomial.smul_eq_C_mul,pderiv_C_mul]
def gp (i:Axis):F→ₗ[ℂ] F where
  toFun f c b:=C (roots (phase c i b))*f (!c) (flip i b)
  map_add' f g:=by funext c b;simp [mul_add]
  map_smul' r f:=by funext c b;simp [MvPolynomial.smul_eq_C_mul];ring

theorem x_apply (i:Axis) (f:F) (c:Bool) (b:Ket):x i f c b=X i*f c b:=rfl
theorem dp_apply (i:Axis) (f:F) (c:Bool) (b:Ket):dp i f c b=pderiv i (f c b):=rfl
theorem gp_apply (i:Axis) (f:F) (c:Bool) (b:Ket):
    gp i f c b=C (roots (phase c i b))*f (!c) (flip i b):=rfl
theorem derivative_product (i j:Axis) (f:F):
    dp i (x j f)=(if i=j then f else 0)+x j (dp i f):=by
  by_cases H:i=j
  · subst j;rw [if_pos rfl]
    funext c b
    simp only [dp_apply,x_apply,Pi.add_apply]
    rw [pderiv_mul,pderiv_X_self,one_mul]
  · rw [if_neg H]
    funext c b
    simp only [dp_apply,x_apply,Pi.add_apply,Pi.zero_apply]
    rw [pderiv_mul,pderiv_X_of_ne (Ne.symm H),zero_mul,zero_add]
theorem gp_compose (i j:Axis) (f:F) (c:Bool) (b:Ket):
    gp i (gp j f) c b=C (roots (total c i j b))*f c (perm i j b):=by
  change C (roots (phase c i b))*(C (roots (phase (!c) j (flip i b)))*f (!(!c)) (perm i j b))=_
  rw [Bool.not_not,total,root_add,map_mul]
  ring
theorem clifford (i j:Axis) (f:F):
    gp i (gp j f)+gp j (gp i f)=if i=j then (2:ℂ) • f else 0:=by
  funext c b
  by_cases H:i=j
  · subst j;rw [if_pos rfl]
    change gp i (gp i f) c b+gp i (gp i f) c b=(2:ℂ) • f c b
    rw [gp_compose,(finite_square c i b).1,(finite_square c i b).2]
    simp [roots,MvPolynomial.smul_eq_C_mul,map_ofNat]
    ring
  · rw [if_neg H]
    change gp i (gp j f) c b+gp j (gp i f) c b=0
    rw [gp_compose,gp_compose,(finite_anti c i j b H).1,(finite_anti c i j b H).2,root_add,map_mul]
    change C (-1:ℂ)*_*_+_*_=0
    rw [map_neg,map_one]
    ring
def actual:Ops F where
  X:=x
  deriv:=dp
  Γ:=gp
  dX:=derivative_product
  dd i j f:=by funext c b;exact pderiv_comm i j _
  XX i j f:=by funext c b;change X i*(X j*f c b)=X j*(X i*f c b);ring
  dΓ i j f:=by
    funext c b
    simp only [dp_apply,gp_apply,pderiv_C_mul]
  XΓ i j f:=by
    funext c b
    simp only [x_apply,gp_apply]
    ring
  ΓΓ:=clifford

def value (n:Axis→ℂ) (f:F):Bool→Ket→ℂ:=fun c b=>eval n (f c b)
theorem value_x (n:Axis→ℂ) (i:Axis) (f:F) (c:Bool) (b:Ket):
    value n (x i f) c b=n i*value n f c b:=by simp [value,x,map_mul]
theorem value_gp (n:Axis→ℂ) (i:Axis) (f:F) (c:Bool) (b:Ket):
    value n (gp i f) c b=roots (phase c i b)*value n f (!c) (flip i b):=by
  simp [value,gp,map_mul]
theorem value_sum {I:Type*} [Fintype I] (n:Axis→ℂ) (f:I→F):
    value n (∑i,f i)=∑i,value n (f i):=by
  funext c b;simp [value,Finset.sum_apply,map_sum]
theorem value_zero (n:Axis→ℂ):value n 0=0:=by funext c b;simp [value]
theorem value_smul (n:Axis→ℂ) (r:ℂ) (f:F):value n (r • f)=r • value n f:=by
  funext c b;simp [value,MvPolynomial.smul_eq_C_mul,smul_eq_mul,map_mul]
theorem value_add (n:Axis→ℂ) (f g:F):value n (f+g)=value n f+value n g:=by
  funext c b;simp [value,map_add]
end AdS4CFT3.D4FluxRaritaActualPolynomialOps
#print axioms AdS4CFT3.D4FluxRaritaActualPolynomialOps.actual
