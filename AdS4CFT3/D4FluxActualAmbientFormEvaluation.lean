import AdS4CFT3.D4FluxActualAmbientHodgeStar
import AdS4CFT3.D4FluxAmbientTangentialHarmonicFormLift
import AdS4CFT3.D4FluxRaritaHomogeneousSphereRestriction

/-! # Actual restriction of homogeneous exterior-valued polynomials

Evaluate the real-coordinate polynomials in the actual exterior
tensor factor at an actual sphere point. Interior normal insertion
and Hodge star commute with evaluation in the precise algebraic
form required by the ambient cone construction. Expand the tensor
in its exterior basis; a homogeneous polynomial form vanishing on
the sphere has every homogeneous scalar coefficient zero by the
already established real-sphere polynomial injectivity theorem.
Thus an ambient mode is not erased by restriction to the sphere. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualAmbientFormEvaluation
open D4FluxAmbientFormOscillator (Axis End compose_apply euler radial)
open D4FluxActualAmbientExteriorForms (P A Form actual left right xP xP_apply pP pP_apply cA right_tmul left_tmul)
open D4FluxActualAmbientHodgeStar (S exbasis hodgeA hodge hodge_tmul)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify eval_injective)
open D4FluxRaritaActualEulerHomogeneity (scalarEuler scalar_add homogeneous_iff)
open MvPolynomial TensorProduct
open scoped TensorProduct

def evaluate (n:Axis→ℂ):Form→ₗ[ℂ] A:=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun p a=>eval n p • a)
    (by intro p q a;rw [map_add,add_smul])
    (by intro r p a;simp [MvPolynomial.smul_eq_C_mul,smul_smul])
    (by intro p a b;rw [smul_add])
    (by intro p r a;rw [smul_comm]))
theorem eval_tmul (n:Axis→ℂ) (p:P) (a:A):evaluate n (p⊗ₜ[ℂ]a)=eval n p • a:=by
  exact TensorProduct.lift.tmul _ _
theorem eval_right (n:Axis→ℂ) (f:End A) (u:Form):
    evaluate n (right f u)=f (evaluate n u):=by
  induction u using TensorProduct.induction_on with
  | zero=>simp
  | tmul p a=>simp [right_tmul,eval_tmul,map_smul]
  | add x y hx hy=>simp [map_add,hx,hy]
theorem eval_x (n:Axis→ℂ) (i:Axis) (u:Form):
    evaluate n (actual.x i u)=n i • evaluate n u:=by
  change evaluate n (left (xP i) u)=_
  induction u using TensorProduct.induction_on with
  | zero=>simp
  | tmul p a=>simp [left_tmul,eval_tmul,xP_apply,map_mul,smul_smul]
  | add x y hx hy=>simp [map_add,hx,hy,smul_add]

def normal (n:Axis→ℂ):End A:=∑i:Axis,n i • cA i
theorem normal_apply (n:Axis→ℂ) (x:A):normal n x=∑i:Axis,n i • cA i x:=by
  simp [normal,LinearMap.sum_apply]
theorem eval_radial (n:Axis→ℂ) (u:Form):
    evaluate n (radial actual u)=normal n (evaluate n u):=by
  rw [radial,compose_apply,map_sum,normal_apply]
  apply Finset.sum_congr rfl
  intro i _
  change evaluate n (right (cA i) (actual.x i u))=_
  rw [eval_right,eval_x,map_smul]
theorem eval_hodge (n:Axis→ℂ) (u:Form):evaluate n (hodge u)=hodgeA (evaluate n u):=eval_right n hodgeA u

def coeff (s:S):Form→ₗ[ℂ] P:=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun p a=>exbasis.repr a s • p)
    (by intro p q a;rw [smul_add])
    (by intro r p a;rw [smul_comm])
    (by intro p a b;simp [map_add,add_smul])
    (by intro p r a;simp [map_smul,smul_smul]))
theorem coeff_tmul (s:S) (p:P) (a:A):coeff s (p⊗ₜ[ℂ]a)=exbasis.repr a s • p:=by
  exact TensorProduct.lift.tmul _ _
theorem coeff_eval (n:Axis→ℂ) (s:S) (u:Form):
    exbasis.repr (evaluate n u) s=eval n (coeff s u):=by
  induction u using TensorProduct.induction_on with
  | zero=>simp
  | tmul p a=>
    simp only [eval_tmul,coeff_tmul,map_smul,Finsupp.smul_apply,smul_eq_mul]
    rw [MvPolynomial.smul_eq_C_mul,map_mul,eval_C,mul_comm]
  | add u v hu hv=>simp [map_add,hu,hv]
theorem reconstruct (u:Form):∑s:S,coeff s u⊗ₜ[ℂ]exbasis s=u:=by
  induction u using TensorProduct.induction_on with
  | zero=>simp
  | tmul p a=>
    simp only [coeff_tmul,TensorProduct.smul_tmul,←TensorProduct.tmul_sum]
    rw [exbasis.sum_repr a]
  | add u v hu hv=>
    simp only [map_add,TensorProduct.add_tmul,Finset.sum_add_distrib,hu,hv]

theorem scalarEuler_smul (r:ℂ) (p:P):scalarEuler (r • p)=r • scalarEuler p:=by
  simp only [scalarEuler,MvPolynomial.smul_eq_C_mul,MvPolynomial.pderiv_C_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _;ring
theorem coeff_euler (s:S) (u:Form):
    coeff s (euler actual u)=scalarEuler (coeff s u):=by
  induction u using TensorProduct.induction_on with
  | zero=>simp [scalarEuler]
  | tmul p a=>
    rw [euler,compose_apply,map_sum]
    simp only [actual,left_tmul,xP_apply,pP_apply,coeff_tmul]
    rw [scalarEuler_smul,scalarEuler,Finset.smul_sum]
  | add u v hu hv=>simp [map_add,scalar_add,hu,hv]
theorem coeff_hom (d:ℕ) (s:S) (u:Form) (h:euler actual u=(d:ℂ) • u):
    (coeff s u).IsHomogeneous d:=by
  apply (homogeneous_iff _ _).mp
  have E:=congrArg (coeff s) h
  rwa [coeff_euler,map_smul] at E
theorem restriction_injective (d:ℕ) {u v:Form}
    (hu:euler actual u=(d:ℂ) • u) (hv:euler actual v=(d:ℂ) • v)
    (H:∀n:Sphere,evaluate (complexify n.1) u=evaluate (complexify n.1) v):u=v:=by
  have E (s:S):coeff s u=coeff s v:=by
    apply eval_injective (coeff_hom d s u hu) (coeff_hom d s v hv)
    intro n
    rw [←coeff_eval,←coeff_eval,H]
  rw [←reconstruct u,←reconstruct v]
  simp only [E]
end D4FluxActualAmbientFormEvaluation
#print axioms AdS4CFT3.D4FluxActualAmbientFormEvaluation.eval_radial
#print axioms AdS4CFT3.D4FluxActualAmbientFormEvaluation.restriction_injective
