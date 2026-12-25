import AdS4CFT3.D4FluxActualHaarExteriorAdjoint

/-! # True spherical de Rham weak adjoint for tangential harmonic forms

The projected Cartesian derivative ∂_i−x_i Euler is a weighted
sum of the genuine scalar orbital derivatives. Actual Haar
rotation Green and real coordinate adjointness yield its
adjoint −P_i+7x_i. Applying this componentwise and combining
with the true exterior creation/contraction adjoint, all
additional radial terms vanish on an actual tangential,
coclosed homogeneous harmonic form. Thus such a form
annihilates every polynomial exterior derivative test in the
actual angular Hilbert space, establishing the reverse weak
physical inclusion, not only a construction of modes. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualHaarFormGradientAdjoint
open D4FluxAmbientFormOscillator (Axis End exterior codiff radial euler degree compose_apply)
open D4FluxAmbientFormGradeShift (euler_c degree_p)
open D4FluxActualAmbientExteriorForms (P Form actual)
open D4FluxActualAmbientHodgeStar (S)
open D4FluxActualAmbientFormEvaluation (coeff)
open D4FluxActualHaarFormHilbertRestriction (H Grade coordinates restrict restrict_coordinate coeff_coordinate coeff_derivative)
open D4FluxActualHaarExteriorAdjoint (wedge_contract coordinate_adjoint coord_pair)
open D4FluxRealSphereRotationalGreen (pair generator green_rotation poly_deriv)
open D4FluxRealSpherePolynomialDensity (coord evalPoly eval_apply)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify complex_unit)
open D4FluxRaritaActualEulerHomogeneity (scalarEuler)
open D4FluxAmbientTangentialHarmonicFormLift (tangentHarmonic tangent_mem coclosed_of_tangent)
open MvPolynomial
open scoped InnerProductSpace

def projectedDerivative (i:Axis) (f:P):P:=pderiv i f-X i*scalarEuler f
theorem scalar_grad_eval (i:Axis) (f:P):
    evalPoly (projectedDerivative i f)=∑j:Axis,evalPoly (X j*generator j i f):=by
  ext n
  let x:=complexify n.1
  have H:(∑j:Axis,(x j)^2)=1:=complex_unit n
  simp only [ContinuousMap.sum_apply,eval_apply]
  change eval x (projectedDerivative i f)=∑j:Axis,eval x (X j*generator j i f)
  simp only [projectedDerivative,scalarEuler,generator,map_sub,map_mul,map_sum,eval_X]
  rw [show (∑j:Axis,x j*(x j*eval x (pderiv i f)-x i*eval x (pderiv j f)))=
      (∑j:Axis,(x j)^2)*eval x (pderiv i f)-x i*(∑j:Axis,x j*eval x (pderiv j f)) by
    simp only [mul_sub,Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl;intro j _;ring
    · apply Finset.sum_congr rfl;intro j _;ring]
  rw [H,one_mul]
theorem generator_product (j i:Axis) (f:P):
    generator j i (X j*f)=X j*generator j i f-(if j=i then 0 else X i*f):=by
  by_cases H:j=i
  · subst i;simp [generator]
  · simp [generator,pderiv_mul,pderiv_X_of_ne H,pderiv_X_self,H];ring
theorem orbital_skew (i j:Axis) (f g:P):
    pair (evalPoly (generator i j f)) (evalPoly g)= -pair (evalPoly f) (evalPoly (generator i j g)):=
  eq_neg_iff_add_eq_zero.mpr (green_rotation i j _ _ _ _ (poly_deriv i j f) (poly_deriv i j g))
theorem one_grad_term (j i:Axis) (f g:P):
    pair (evalPoly (X j*generator j i f)) (evalPoly g)=
      -pair (evalPoly f) (evalPoly (X j*generator j i g))+
        (if j=i then 0 else pair (evalPoly f) (evalPoly (X i*g))):=by
  rw [coord_pair,orbital_skew,generator_product,map_sub]
  have E:∀u v w:C(Sphere,ℂ),pair u (v-w)=pair u v-pair u w:=by
    intro u v w;simp [pair,map_sub,inner_sub_right]
  rw [E,neg_sub]
  by_cases H:j=i <;>simp [H,pair] <;>abel
theorem scalar_gradient_green (i:Axis) (f g:P):
    pair (evalPoly (projectedDerivative i f)) (evalPoly g)=
      -pair (evalPoly f) (evalPoly (projectedDerivative i g))+
        (7:ℂ)*pair (evalPoly f) (evalPoly (X i*g)):=by
  rw [scalar_grad_eval,scalar_grad_eval]
  simp only [pair,map_sum,sum_inner,inner_sum]
  -- Restore the pair form before applying the checked one-term identity.
  change (∑j:Axis,pair (evalPoly (X j*generator j i f)) (evalPoly g))=_
  simp only [one_grad_term,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  congr 1
  have E (j:Axis):(if j=i then 0 else pair (evalPoly f) (evalPoly (X i*g)))=
    pair (evalPoly f) (evalPoly (X i*g))-(if j=i then pair (evalPoly f) (evalPoly (X i*g)) else 0):=by
      by_cases H:j=i <;>simp [H]
  simp only [E,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,nsmul_eq_mul]
  simp only [pair]
  ring

def gradOp (i:Axis):End Form:=actual.p i-(actual.x i).comp (euler actual)
theorem grad_apply (i:Axis) (T:Form):gradOp i T=actual.p i T-actual.x i (euler actual T):=rfl
theorem coeff_euler (s:S) (T:Form):coeff s (euler actual T)=scalarEuler (coeff s T):=by
  simp only [euler,compose_apply,map_sum,coeff_coordinate,coeff_derivative,scalarEuler]
theorem coeff_grad (i:Axis) (s:S) (T:Form):coeff s (gradOp i T)=projectedDerivative i (coeff s T):=by
  simp [grad_apply,projectedDerivative,coeff_coordinate,coeff_derivative,coeff_euler,map_sub]
theorem grad_adjoint (p:ℕ) (i:Axis) (T U:Form):
    inner ℂ (restrict p (gradOp i T)) (restrict p U)=
      -inner ℂ (restrict p T) (restrict p (gradOp i U))+
        (7:ℂ)*inner ℂ (restrict p T) (restrict p (actual.x i U)):=by
  rw [PiLp.inner_apply,PiLp.inner_apply,PiLp.inner_apply,←Finset.sum_neg_distrib,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  change pair (evalPoly (coeff s.1 (gradOp i T))) (evalPoly (coeff s.1 U))=
    -pair (evalPoly (coeff s.1 T)) (evalPoly (coeff s.1 (gradOp i U)))+
      (7:ℂ)*pair (evalPoly (coeff s.1 T)) (evalPoly (coeff s.1 (actual.x i U)))
  rw [coeff_grad,coeff_grad,coeff_coordinate]
  exact scalar_gradient_green i _ _

theorem grad_contraction_sum (T:Form):
    (∑i:Axis,gradOp i (actual.c i T))=codiff actual T-radial actual (euler actual T):=by
  simp only [grad_apply,Finset.sum_sub_distrib,codiff,radial,compose_apply,euler_c,actual.pc,actual.xc]

theorem derivative_weak_zero {n p:ℕ} {T U:Form}
    (hT:degree actual T=(p:ℂ) • T)
    (hU:U∈tangentHarmonic actual (n:ℂ) ((p+1:ℕ):ℂ)):
    inner ℂ (restrict (p+1) (exterior actual T)) (restrict (p+1) U)=0:=by
  have H:=(tangent_mem actual _ _ _).mp hU
  have E:codiff actual U=0:=coclosed_of_tangent actual hU
  have hRad:radial actual U=0:=H.2
  have each (i:Axis):
      inner ℂ (restrict (p+1) (actual.w i (actual.p i T))) (restrict (p+1) U)=
        -inner ℂ (restrict p T) (restrict p (gradOp i (actual.c i U)))+
          (7:ℂ)*inner ℂ (restrict p T) (restrict p (actual.x i (actual.c i U)))+
          inner ℂ (restrict p (euler actual T)) (restrict p (actual.x i (actual.c i U))):=by
    have hP:degree actual (actual.p i T)=(p:ℂ) • actual.p i T:=by rw [degree_p,hT,map_smul]
    rw [wedge_contract p i hP H.1.1.2]
    rw [show actual.p i T=gradOp i T+actual.x i (euler actual T) by rw [grad_apply,sub_add_cancel],
      map_add,inner_add_left,grad_adjoint,coordinate_adjoint]
  rw [exterior,compose_apply,map_sum,sum_inner]
  simp only [each,Finset.sum_add_distrib,Finset.sum_neg_distrib,←Finset.mul_sum,←inner_sum,←map_sum]
  rw [grad_contraction_sum]
  have R:(∑i:Axis,actual.x i (actual.c i U))=radial actual U:=by
    simp only [radial,compose_apply,actual.xc]
  rw [R,H.1.1.1,map_smul,hRad,smul_zero,E,sub_zero,map_zero,inner_zero_right]
  norm_num
end D4FluxActualHaarFormGradientAdjoint
#print axioms AdS4CFT3.D4FluxActualHaarFormGradientAdjoint.scalar_gradient_green
#print axioms AdS4CFT3.D4FluxActualHaarFormGradientAdjoint.derivative_weak_zero
