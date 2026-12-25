import AdS4CFT3.D4FluxActualAmbientHodgeStar
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Invertible complex null coframe for the actual polynomial exterior algebra

In each of the four Cartesian planes use plus/minus complex
null coordinates and covectors. The explicit inverse takes
their half-sum and their difference divided by 2i. The same
linear transform is proved inverse on arbitrary complex-module
vectors, then realized both as a genuine polynomial algebra
automorphism and as an actual covector basis change. Their
tensor product is a second true basis of the ambient exterior
polynomial form space. This is the basis on which the
simultaneous Hopf generator and geometric circle action
will be diagonalized, not a basis of formal charge labels. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualNullCoframeTransform
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (P A Form zeroQ)
open D4FluxActualAmbientHodgeStar (S cobasis)
open MvPolynomial
open scoped TensorProduct

def evenAxis (a:Fin 4):Axis:=⟨2*a.1,by omega⟩
def oddAxis (a:Fin 4):Axis:=⟨2*a.1+1,by omega⟩
def plane (i:Axis):Fin 4:=Fin.ofNat 4 (i.val/2)
def positive (i:Axis):Bool:=decide (i.val%2=0)
def weight (i:Axis):ℤ:=if positive i then 1 else -1

theorem plane_even:∀a:Fin 4,plane (evenAxis a)=a:=by decide
theorem plane_odd:∀a:Fin 4,plane (oddAxis a)=a:=by decide
theorem positive_even:∀a:Fin 4,positive (evenAxis a)=true:=by decide
theorem positive_odd:∀a:Fin 4,positive (oddAxis a)=false:=by decide
theorem axis_cases:∀i:Axis,(if positive i then evenAxis (plane i) else oddAxis (plane i))=i:=by decide
theorem weight_even (a:Fin 4):weight (evenAxis a)=1:=by simp [weight,positive_even]
theorem weight_odd (a:Fin 4):weight (oddAxis a)= -1:=by simp [weight,positive_odd]

section Transform
variable {E:Type*} [AddCommGroup E] [Module ℂ E]
def nullify (x:Axis→E) (i:Axis):E:=
  x (evenAxis (plane i))+(Complex.I*(weight i:ℂ)) • x (oddAxis (plane i))
def unnullify (x:Axis→E) (i:Axis):E:=
  if positive i then (1/2:ℂ) • (x (evenAxis (plane i))+x (oddAxis (plane i)))
  else (-Complex.I/2) • (x (evenAxis (plane i))-x (oddAxis (plane i)))
theorem null_even (x:Axis→E) (a:Fin 4):nullify x (evenAxis a)=x (evenAxis a)+Complex.I • x (oddAxis a):=by
  simp [nullify,plane_even,weight_even]
theorem null_odd (x:Axis→E) (a:Fin 4):nullify x (oddAxis a)=x (evenAxis a)-Complex.I • x (oddAxis a):=by
  simp [nullify,plane_odd,weight_odd,sub_eq_add_neg,neg_smul]
theorem unnull_even (x:Axis→E) (a:Fin 4):unnullify x (evenAxis a)=
    (1/2:ℂ) • (x (evenAxis a)+x (oddAxis a)):=by
  simp [unnullify,plane_even,positive_even]
theorem unnull_odd (x:Axis→E) (a:Fin 4):unnullify x (oddAxis a)=
    (-Complex.I/2) • (x (evenAxis a)-x (oddAxis a)):=by
  simp [unnullify,plane_odd,positive_odd]
theorem null_inverse (x:Axis→E) (i:Axis):nullify (unnullify x) i=x i:=by
  have H:=axis_cases i
  by_cases P:positive i
  · rw [if_pos P] at H
    rw [←H,null_even,unnull_even,unnull_odd]
    simp only [smul_add,smul_sub,smul_smul]
    rw [show Complex.I*(-Complex.I/2)=1/2 by rw [←mul_div_assoc,mul_neg,Complex.I_mul_I];norm_num]
    module
  · rw [if_neg P] at H
    rw [←H,null_odd,unnull_even,unnull_odd]
    simp only [smul_add,smul_sub,smul_smul]
    rw [show Complex.I*(-Complex.I/2)=1/2 by rw [←mul_div_assoc,mul_neg,Complex.I_mul_I];norm_num]
    module
theorem inverse_null (x:Axis→E) (i:Axis):unnullify (nullify x) i=x i:=by
  have H:=axis_cases i
  by_cases P:positive i
  · rw [if_pos P] at H
    rw [←H,unnull_even,null_even,null_odd]
    module
  · rw [if_neg P] at H
    rw [←H,unnull_odd,null_even,null_odd]
    simp only [sub_eq_add_neg,smul_add,smul_neg,smul_smul]
    rw [show (-Complex.I/2)*Complex.I=1/2 by rw [div_mul_eq_mul_div,neg_mul,Complex.I_mul_I];norm_num]
    module
end Transform

abbrev Coframe:=D4FluxActualAmbientExteriorForms.Cov
def realCov : Axis → Coframe :=D4FluxActualAmbientExteriorForms.basis
def nullCov:Axis → Coframe:=nullify realCov
def invCov:Axis → Coframe:=unnullify realCov
def covTransform:Coframe →ₗ[ℂ] Coframe:=cobasis.constr ℂ nullCov
def covInverse:Coframe →ₗ[ℂ] Coframe:=cobasis.constr ℂ invCov
theorem cov_basis (i:Axis):cobasis i=realCov i:=by simp [cobasis,realCov,D4FluxActualAmbientExteriorForms.basis,Pi.basisFun_apply]
theorem covTransform_basis (i:Axis):covTransform (realCov i)=nullCov i:=by
  rw [←cov_basis,covTransform,Module.Basis.constr_basis]
theorem covInverse_basis (i:Axis):covInverse (realCov i)=invCov i:=by
  rw [←cov_basis,covInverse,Module.Basis.constr_basis]
theorem nullify_map {E F:Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (L:E→ₗ[ℂ] F) (x:Axis→E) (i:Axis):L (nullify x i)=nullify (fun a=>L (x a)) i:=by
  simp [nullify,map_add,map_smul]
theorem unnullify_map {E F:Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (L:E→ₗ[ℂ] F) (x:Axis→E) (i:Axis):L (unnullify x i)=unnullify (fun a=>L (x a)) i:=by
  by_cases H:positive i <;>simp [unnullify,H,map_smul,map_add,map_sub]
theorem covInverse_left:covInverse.comp covTransform=LinearMap.id:=by
  apply cobasis.ext
  intro i
  rw [cov_basis,LinearMap.comp_apply,covTransform_basis,LinearMap.id_apply,nullCov,nullify_map]
  simpa [covInverse_basis,invCov] using null_inverse realCov i
theorem covInverse_right:covTransform.comp covInverse=LinearMap.id:=by
  apply cobasis.ext
  intro i
  rw [cov_basis,LinearMap.comp_apply,covInverse_basis,LinearMap.id_apply,invCov,unnullify_map]
  simpa [covTransform_basis,nullCov] using inverse_null realCov i

def covEquiv:Coframe ≃ₗ[ℂ] Coframe:=LinearEquiv.ofLinear covTransform covInverse covInverse_right covInverse_left
def nullCobasis:Module.Basis Axis ℂ Coframe:=cobasis.map covEquiv
theorem nullCobasis_apply (i:Axis):nullCobasis i=nullCov i:=by
  rw [nullCobasis,Module.Basis.map_apply,cov_basis]
  exact covTransform_basis i
def nullExbasis:Module.Basis S ℂ A:=nullCobasis.ExteriorAlgebra

def nullX:Axis→P:=nullify X
def invX:Axis→P:=unnullify X
def polynomialTransform:P→ₐ[ℂ] P:=aeval nullX
def polynomialInverse:P→ₐ[ℂ] P:=aeval invX
theorem poly_X (i:Axis):polynomialTransform (X i)=nullX i:=by simp [polynomialTransform]
theorem inv_X (i:Axis):polynomialInverse (X i)=invX i:=by simp [polynomialInverse]
theorem poly_C (r:ℂ):polynomialTransform (C r)=C r:=by simp [polynomialTransform]
theorem inv_C (r:ℂ):polynomialInverse (C r)=C r:=by simp [polynomialInverse]
theorem poly_inverse_coord (i:Axis):polynomialInverse (nullX i)=X i:=by
  rw [nullX,show polynomialInverse (nullify X i)=nullify (fun a=>polynomialInverse (X a)) i
    from nullify_map polynomialInverse.toLinearMap X i]
  simpa [inv_X,invX] using null_inverse (X:Axis→P) i
theorem inverse_poly_coord (i:Axis):polynomialTransform (invX i)=X i:=by
  rw [invX,show polynomialTransform (unnullify X i)=unnullify (fun a=>polynomialTransform (X a)) i
    from unnullify_map polynomialTransform.toLinearMap X i]
  simpa [poly_X,nullX] using inverse_null (X:Axis→P) i
theorem poly_left (f:P):polynomialInverse (polynomialTransform f)=f:=by
  induction f using MvPolynomial.induction_on with
  | C r=>rw [poly_C,inv_C]
  | add f g hf hg=>simp [map_add,hf,hg]
  | mul_X f i hf=>rw [map_mul,map_mul,hf,poly_X,poly_inverse_coord]
theorem poly_right (f:P):polynomialTransform (polynomialInverse f)=f:=by
  induction f using MvPolynomial.induction_on with
  | C r=>rw [inv_C,poly_C]
  | add f g hf hg=>simp [map_add,hf,hg]
  | mul_X f i hf=>rw [map_mul,map_mul,hf,inv_X,inverse_poly_coord]
def polyEquiv:P≃ₗ[ℂ] P:=LinearEquiv.ofLinear polynomialTransform.toLinearMap polynomialInverse.toLinearMap
  (LinearMap.ext poly_right) (LinearMap.ext poly_left)
def nullPolyBasis:Module.Basis (Axis→₀ℕ) ℂ P:=(MvPolynomial.basisMonomials Axis ℂ).map polyEquiv
def nullTensorBasis:Module.Basis ((Axis→₀ℕ)×S) ℂ Form:=nullPolyBasis.tensorProduct nullExbasis
theorem nullTensor_apply (e:Axis→₀ℕ) (s:S):
    nullTensorBasis (e,s)=polynomialTransform (monomial e 1)⊗ₜ[ℂ]nullExbasis s:=by
  rw [nullTensorBasis,Module.Basis.tensorProduct_apply,nullPolyBasis,Module.Basis.map_apply,
    MvPolynomial.coe_basisMonomials]
  rfl
end D4FluxActualNullCoframeTransform
#print axioms AdS4CFT3.D4FluxActualNullCoframeTransform.null_inverse
#print axioms AdS4CFT3.D4FluxActualNullCoframeTransform.covEquiv
#print axioms AdS4CFT3.D4FluxActualNullCoframeTransform.nullTensorBasis
