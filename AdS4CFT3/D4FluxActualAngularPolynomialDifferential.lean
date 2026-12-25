import AdS4CFT3.D4FluxActualTangentialSphereStar
import AdS4CFT3.D4FluxActualHaarFormGradientAdjoint

/-! # The actual spherical de Rham derivative descends to polynomial restrictions

A polynomial representative may vanish on the sphere without
vanishing in ambient space. Thus the ambient derivative itself
does not descend. Genuine scalar rotational derivative uniqueness
shows that every projected derivative K_i of a vanishing scalar
restriction also vanishes on the sphere. Componentwise this
holds for exterior forms. Decompose the actual exterior derivative
as Σ wedge_i K_i plus the purely normal term X Euler; the true
tangential projection kills the latter. Consequently the actual
angular d and Hodge star both respect the evaluation kernel, and
can be used on the actual evaluated polynomial angular spaces. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualAngularPolynomialDifferential
open D4FluxAmbientFormOscillator (Axis End exterior wedgeRadial euler radial degree compose_apply)
open D4FluxAmbientDualRadialOscillator (radiusSquare)
open D4FluxActualAmbientExteriorForms (P A Form actual right wA)
open D4FluxActualAmbientHodgeStar (S hodge exbasis)
open D4FluxActualAmbientFormEvaluation (evaluate eval_x eval_radial eval_right eval_hodge coeff coeff_eval)
open D4FluxActualHaarFormHilbertRestriction (restrict H coordinates restrict_coordinate wrong_coeff_zero)
open D4FluxActualHaarFormGradientAdjoint (projectedDerivative scalar_grad_eval gradOp grad_apply coeff_grad)
open D4FluxRealSphereRotationalGreen (pull generator poly_deriv)
open D4FluxRealSpherePolynomialDensity (evalPoly eval_apply)
open D4FluxRealSphereAngularMeasure (embed embed_inj)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify)
open D4FluxActualSphericalFormHodgeLaplacian (tangentProject tangentProject_apply tangentProject_wedge sphereD)
open D4FluxActualTangentialSphereStar (sphereStar sphereStar_apply)
open MvPolynomial

def vanishes (T:Form):Prop:=∀x:Sphere,evaluate (complexify x.1) T=0
theorem generator_vanishes {f:P} (h:evalPoly f=0) (i j:Axis):evalPoly (generator i j f)=0:=by
  have E:=poly_deriv i j f
  rw [h] at E
  have W:HasDerivAt (fun t=>pull i j t (0:C(Sphere,ℂ))) 0 0:=by
    have K:(fun t:ℝ=>pull i j t (0:C(Sphere,ℂ)))=(fun _:ℝ=>(0:C(Sphere,ℂ))):=by
      funext t
      ext x
      simp [pull]
    rw [K]
    exact hasDerivAt_const (x:= (0:ℝ)) (c:= (0:C(Sphere,ℂ)))
  exact E.unique W
theorem scalar_projected_vanishes {f:P} (h:evalPoly f=0) (i:Axis):
    evalPoly (projectedDerivative i f)=0:=by
  rw [scalar_grad_eval]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_mul,generator_vanishes h,mul_zero]
theorem coeff_vanishes {T:Form} (h:vanishes T) (s:S):evalPoly (coeff s T)=0:=by
  ext x
  rw [eval_apply,←coeff_eval,h x,map_zero,Finsupp.zero_apply,ContinuousMap.zero_apply]
theorem vanishes_of_coeff {T:Form} (h:∀s:S,evalPoly (coeff s T)=0):vanishes T:=by
  intro x
  apply exbasis.repr.injective
  ext s
  rw [coeff_eval,←eval_apply,h s,map_zero,Finsupp.zero_apply,ContinuousMap.zero_apply]
theorem grad_vanishes {T:Form} (h:vanishes T) (a:Axis):vanishes (gradOp a T):=by
  apply vanishes_of_coeff
  intro s
  rw [coeff_grad]
  exact scalar_projected_vanishes (coeff_vanishes h s) a
theorem restrict_zero_iff {p:ℕ} {T:Form} (h:degree actual T=(p:ℂ) • T):
    restrict p T=0↔vanishes T:=by
  constructor
  · intro E
    apply vanishes_of_coeff
    intro s
    by_cases hs:s.card=p
    · have K:=congrArg (fun v:H p=>coordinates p v ⟨s,hs⟩) E
      rw [restrict_coordinate,map_zero,Pi.zero_apply] at K
      apply embed_inj
      simpa using K
    · rw [wrong_coeff_zero h hs,map_zero]
  · intro E
    apply (coordinates p).injective
    funext s
    rw [restrict_coordinate,coeff_vanishes E s.1,map_zero,map_zero,Pi.zero_apply]
theorem eval_wedge (x:Sphere) (T:Form):
    evaluate (complexify x.1) (wedgeRadial actual T)=
      ∑a:Axis,complexify x.1 a • wA a (evaluate (complexify x.1) T):=by
  simp only [wedgeRadial,compose_apply,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  change evaluate (complexify x.1) (right (wA a) (actual.x a T))=_
  rw [eval_right,eval_x,map_smul]
theorem eval_radius (x:Sphere) (T:Form):
    evaluate (complexify x.1) (radiusSquare actual T)=evaluate (complexify x.1) T:=by
  have E:(∑a:Axis,(complexify x.1 a)^2)=1:=D4FluxRaritaHomogeneousSphereRestriction.complex_unit x
  simp only [radiusSquare,compose_apply,map_sum,eval_x,smul_smul,←Finset.sum_smul,←pow_two,E,one_smul]
theorem proj_vanishes {T:Form} (h:vanishes T):vanishes (tangentProject T):=by
  intro x
  rw [tangentProject_apply,map_sub,eval_radius,eval_wedge,eval_radial,h x]
  simp
theorem star_vanishes (p:ℕ) {T:Form} (h:vanishes T):vanishes (sphereStar p T):=by
  intro x
  rw [sphereStar_apply,map_smul,eval_radial,eval_hodge,h x]
  simp
theorem derivative_split (T:Form):
    exterior actual T=(∑a:Axis,actual.w a (gradOp a T))+wedgeRadial actual (euler actual T):=by
  simp only [grad_apply,map_sub,Finset.sum_sub_distrib,exterior,wedgeRadial,compose_apply]
  abel
theorem derivative_vanishes {T:Form} (h:vanishes T):vanishes (sphereD T):=by
  change vanishes (tangentProject (exterior actual T))
  rw [derivative_split,map_add,tangentProject_wedge,add_zero]
  apply proj_vanishes
  intro x
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro a _
  change evaluate (complexify x.1) (right (wA a) (gradOp a T))=0
  rw [eval_right,grad_vanishes h a x,map_zero]
end D4FluxActualAngularPolynomialDifferential
#print axioms AdS4CFT3.D4FluxActualAngularPolynomialDifferential.derivative_vanishes
