import AdS4CFT3.D4FluxWeakTTModeTangency

/-! # Actual projected gradient adjoint on the round sphere

The projected gradient is a coordinate-weighted sum of genuine
orbital derivatives. The product derivative of the weight
contributes exactly −7 times the normal coordinate. The adjoint
of the gradient is therefore −divergence plus 7 times the radial
contraction; for a tangent field only divergence remains. This
checks the weak divergence test as a real angular integration by
parts, rather than prescribing its adjoint on an assumed basis. -/
noncomputable section
namespace AdS4CFT3.D4FluxPolynomialGradientGreen
open MvPolynomial
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open D4FluxRaritaActualPolynomialOps (P F actual dp_apply x_apply)
open D4FluxRealSpherePolynomialDensity (coord evalPoly eval_apply)
open D4FluxRealSphereRotationalGreen (pair generator poly_deriv green_rotation)
open D4FluxWeakTTModeTangency (pair_coord)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify complex_unit)
open D4FluxAmbientSphereCliffordSplit (unit)
open scoped InnerProductSpace
abbrev FC:=C(Sphere,ℂ)
def grad (a:Axis) (f:P):P:=pderiv a f-X a*(∑i:Axis,X i*pderiv i f)
theorem eval_grad (a:Axis) (f:P):
    evalPoly (grad a f)=∑i:Axis,coord i*evalPoly (generator i a f):=by
  ext n
  let x:=complexify n.1
  have H:(∑i:Axis,(x i)^2)=1:=complex_unit n
  simp only [ContinuousMap.sum_apply,ContinuousMap.mul_apply,eval_apply]
  change eval x (grad a f)=∑i:Axis,x i*eval x (generator i a f)
  simp only [grad,generator,map_sub,map_mul,map_sum,eval_X]
  rw [show (∑i:Axis,x i*(x i*eval x (pderiv a f)-x a*eval x (pderiv i f)))=
      (∑i:Axis,(x i)^2)*eval x (pderiv a f)-x a*(∑i:Axis,x i*eval x (pderiv i f)) by
    simp only [mul_sub,Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl;intro i _;ring
    · apply Finset.sum_congr rfl;intro i _;ring]
  rw [H,one_mul]

theorem generator_product (i a:Axis) (f:P):
    generator i a (X i*f)=X i*generator i a f-(if i=a then 0 else X a*f):=by
  by_cases H:i=a
  · subst a;simp [generator]
  · simp [generator,pderiv_mul,pderiv_X_of_ne H,pderiv_X_self,H]
    ring

theorem scalar_pair_add_left (f g h:FC):pair (f+g) h=pair f h+pair g h:=by
  simp [pair,map_add,inner_add_left]
theorem scalar_pair_add_right (f g h:FC):pair f (g+h)=pair f g+pair f h:=by
  simp [pair,map_add,inner_add_right]
theorem scalar_pair_sub_right (f g h:FC):pair f (g-h)=pair f g-pair f h:=by
  simp [pair,map_sub,inner_sub_right]
theorem scalar_pair_sum_left {I:Type*} [Fintype I] (f:I→FC) (g:FC):
    pair (∑i,f i) g=∑i,pair (f i) g:=by simp [pair,map_sum,sum_inner]
theorem scalar_pair_sum_right {I:Type*} [Fintype I] (f:FC) (g:I→FC):
    pair f (∑i,g i)=∑i,pair f (g i):=by simp [pair,map_sum,inner_sum]

theorem eval_weight (a:Axis) (f:P):evalPoly (X a*f)=coord a*evalPoly f:=by
  rw [map_mul,show evalPoly (X a)=coord a from aeval_X coord a]

theorem orbital_skew (i a:Axis) (f g:P):
    pair (evalPoly (generator i a f)) (evalPoly g)=
      -pair (evalPoly f) (evalPoly (generator i a g)):=by
  exact eq_neg_iff_add_eq_zero.mpr (green_rotation i a _ _ _ _
    (poly_deriv i a f) (poly_deriv i a g))

theorem each_gradient_term (i a:Axis) (f g:P):
    pair (coord i*evalPoly (generator i a f)) (evalPoly g)=
      -pair (evalPoly f) (coord i*evalPoly (generator i a g))+
        (if i=a then 0 else pair (evalPoly f) (coord a*evalPoly g)):=by
  rw [pair_coord,←eval_weight,orbital_skew,generator_product,map_sub,scalar_pair_sub_right,
    eval_weight,neg_sub]
  by_cases H:i=a
  · simp [H,pair]
  · rw [if_neg H,if_neg H,eval_weight]
    abel

theorem gradient_green (a:Axis) (f g:P):
    pair (evalPoly (grad a f)) (evalPoly g)=
      -pair (evalPoly f) (evalPoly (grad a g))+
        (7:ℂ)*pair (evalPoly f) (coord a*evalPoly g):=by
  rw [eval_grad,eval_grad,scalar_pair_sum_left,scalar_pair_sum_right]
  simp only [each_gradient_term,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  congr 1
  have E (i:Axis):(if i=a then 0 else pair (evalPoly f) (coord a*evalPoly g))=
    pair (evalPoly f) (coord a*evalPoly g)-(if i=a then pair (evalPoly f) (coord a*evalPoly g) else 0):=by
      by_cases H:i=a <;>simp [H]
  simp only [E,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,nsmul_eq_mul]
  ring
end D4FluxPolynomialGradientGreen
#print axioms AdS4CFT3.D4FluxPolynomialGradientGreen.gradient_green
