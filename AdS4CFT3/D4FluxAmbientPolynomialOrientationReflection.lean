import AdS4CFT3.D4FluxExteriorOrientationReflection

/-! # Simultaneous orientation reflection in polynomial coefficients and forms

The first real Cartesian coordinate and its covector are both
reflected. Polynomial multiplication and genuine partial
derivatives transform with the same coordinate sign by a direct
polynomial induction. Combining the two signs on tensor factors
shows the true exterior derivative, codifferential, Euler and form
degree commute with orientation reflection, whereas Hodge star
anticommutes with it. -/
noncomputable section
namespace AdS4CFT3.D4FluxAmbientPolynomialOrientationReflection
open D4FluxAmbientFormOscillator (Axis End compose_apply degree exterior codiff euler)
open D4FluxActualAmbientExteriorForms (P A Form actual left right left_tmul right_tmul wA cA pP_apply xP_apply)
open D4FluxActualAmbientHodgeStar (hodge hodgeA)
open D4FluxExteriorOrientationReflection (axisSign axis_square reflectionA reflect_wedge reflect_contract reflect_hodge reflection_involutive)
open MvPolynomial TensorProduct
open scoped TensorProduct

def reflectP:P→ₐ[ℂ] P:=aeval fun i=>C (axisSign i)*X i
theorem reflect_X (i:Axis):reflectP (X i)=C (axisSign i)*X i:=by simp [reflectP]
theorem reflect_C (r:ℂ):reflectP (C r)=C r:=by simp [reflectP]
theorem reflect_coordinate_twice (i:Axis):reflectP (reflectP (X i))=X i:=by
  rw [reflect_X,map_mul,reflect_C,reflect_X,←mul_assoc,←map_mul,axis_square,map_one,one_mul]
theorem reflectP_involution (p:P):reflectP (reflectP p)=p:=by
  induction p using MvPolynomial.induction_on with
  | C a=>rw [reflect_C,reflect_C]
  | add p q hp hq=>simp [map_add,hp,hq]
  | mul_X p i hp=>rw [map_mul,map_mul,hp,reflect_coordinate_twice]
theorem reflect_derivative (i:Axis) (p:P):
    pderiv i (reflectP p)=C (axisSign i)*reflectP (pderiv i p):=by
  induction p using MvPolynomial.induction_on with
  | C a=>simp [reflect_C,pderiv_C]
  | add p q hp hq=>simp [map_add,hp,hq,mul_add]
  | mul_X p j hp=>
    rw [map_mul,pderiv_mul,hp,reflect_X,pderiv_C_mul]
    simp only [pderiv_mul,map_add,map_mul,reflect_X,mul_add]
    by_cases H:j=i
    · subst j;simp [pderiv_X_self];ring
    · simp [pderiv_X_of_ne H,mul_assoc]

def reflect:End Form:=TensorProduct.map reflectP.toLinearMap reflectionA
theorem reflect_tmul (p:P) (a:A):reflect (p⊗ₜ[ℂ]a)=reflectP p⊗ₜ[ℂ]reflectionA a:=by simp [reflect]
theorem reflect_involution (T:Form):reflect (reflect T)=T:=by
  induction T using TensorProduct.induction_on with
  | zero=>simp
  | tmul p a=>simp [reflect_tmul,reflectP_involution,reflection_involutive]
  | add u v hu hv=>simp [map_add,hu,hv]
theorem reflect_w (i:Axis) (T:Form):
    reflect (actual.w i T)=axisSign i • actual.w i (reflect T):=by
  induction T using TensorProduct.induction_on with
  | zero=>simp
  | tmul p a=>simp [actual,reflect_tmul,right_tmul,reflect_wedge,TensorProduct.tmul_smul]
  | add u v hu hv=>simp [map_add,hu,hv,smul_add]
theorem reflect_c (i:Axis) (T:Form):
    reflect (actual.c i T)=axisSign i • actual.c i (reflect T):=by
  induction T using TensorProduct.induction_on with
  | zero=>simp
  | tmul p a=>simp [actual,reflect_tmul,right_tmul,reflect_contract,TensorProduct.tmul_smul]
  | add u v hu hv=>simp [map_add,hu,hv,smul_add]
theorem reflect_x (i:Axis) (T:Form):
    reflect (actual.x i T)=axisSign i • actual.x i (reflect T):=by
  induction T using TensorProduct.induction_on with
  | zero=>simp
  | tmul p a=>
    simp only [actual,left_tmul,reflect_tmul,xP_apply,map_mul,reflect_X,←mul_assoc,←MvPolynomial.smul_eq_C_mul,
      TensorProduct.smul_tmul']
    rw [smul_mul_assoc]
  | add u v hu hv=>simp [map_add,hu,hv,smul_add]
theorem reflect_p (i:Axis) (T:Form):
    reflect (actual.p i T)=axisSign i • actual.p i (reflect T):=by
  induction T using TensorProduct.induction_on with
  | zero=>simp
  | tmul p a=>
    simp only [actual,left_tmul,reflect_tmul,pP_apply]
    have H:=reflect_derivative i p
    have E:reflectP (pderiv i p)=C (axisSign i)*pderiv i (reflectP p):=by
      rw [H,←mul_assoc,←map_mul,axis_square,map_one,one_mul]
    rw [E,←MvPolynomial.smul_eq_C_mul,TensorProduct.smul_tmul']
  | add u v hu hv=>simp [map_add,hu,hv,smul_add]
theorem reflect_star (T:Form):reflect (hodge T)= -hodge (reflect T):=by
  induction T using TensorProduct.induction_on with
  | zero=>simp
  | tmul p a=>simp [hodge,right_tmul,reflect_tmul,reflect_hodge,TensorProduct.tmul_neg]
  | add u v hu hv=>simp only [map_add,hu,hv,neg_add]

theorem reflect_d (T:Form):reflect (exterior actual T)=exterior actual (reflect T):=by
  simp only [exterior,compose_apply,map_sum,reflect_p,reflect_w,map_smul,smul_smul,axis_square,one_smul]
theorem reflect_codiff (T:Form):reflect (codiff actual T)=codiff actual (reflect T):=by
  simp only [codiff,compose_apply,map_sum,reflect_p,reflect_c,map_smul,smul_smul,axis_square,one_smul]
theorem reflect_euler (T:Form):reflect (euler actual T)=euler actual (reflect T):=by
  simp only [euler,compose_apply,map_sum,reflect_x,reflect_p,map_smul,smul_smul,axis_square,one_smul]
theorem reflect_degree (T:Form):reflect (degree actual T)=degree actual (reflect T):=by
  simp only [degree,compose_apply,map_sum,reflect_w,reflect_c,map_smul,smul_smul,axis_square,one_smul]
end D4FluxAmbientPolynomialOrientationReflection
#print axioms AdS4CFT3.D4FluxAmbientPolynomialOrientationReflection.reflect_involution
#print axioms AdS4CFT3.D4FluxAmbientPolynomialOrientationReflection.reflect_d
#print axioms AdS4CFT3.D4FluxAmbientPolynomialOrientationReflection.reflect_codiff
#print axioms AdS4CFT3.D4FluxAmbientPolynomialOrientationReflection.reflect_star
