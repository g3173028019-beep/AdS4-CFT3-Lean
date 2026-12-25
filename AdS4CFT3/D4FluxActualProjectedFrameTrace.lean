import AdS4CFT3.D4FluxActualScalarProjectedTrace

/-! # The projected Cartesian frame has zero traced Levi-Civita correction

The eight vector fields K_a=e_a−x_a n form the ambient
projected frame, with pointwise components P_aj. Their
Levi-Civita derivative is the true tangential projection
of the Cartesian derivative. Compute ∇_{K_a} K_a exactly:
the derivative of the first x factor is purely normal and
is killed by P; the remaining derivative gives −x_a K_a.
Summing over a therefore vanishes identically. This justifies
using the traced projected scalar derivative in the actual
tensor rough Laplace calculation, rather than silently
dropping the connection on the derivative direction. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualProjectedFrameTrace
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxActualTensorIntrinsicConnection (ev coord projector r2 ev_r2 ev_mul ev_sub project_one)
open D4FluxActualHaarFormGradientAdjoint (projectedDerivative)
open D4FluxActualTensorRoughLaplacian (K_mul K_X)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify complex_unit)
open D4FluxRaritaActualEulerHomogeneity (scalarEuler)
open MvPolynomial

def Pfield (a j:Axis):P:=(if a=j then 1 else 0)-X a*X j
theorem normal_unit (x:Sphere):∑a:Axis,coord x a*coord x a=1:=by
  have E:(∑a:Axis,(complexify x.1 a)^2)=1:=complex_unit x
  simpa [coord,pow_two] using E
theorem projector_normal (x:Sphere) (i:Axis):∑j:Axis,projector x i j*coord x j=0:=by
  rw [project_one x i,normal_unit x,mul_one,sub_self]
theorem projector_sym (x:Sphere) (i j:Axis):projector x i j=projector x j i:=by simp [projector,eq_comm,mul_comm]
theorem projector_idempotent (x:Sphere) (i a:Axis):
    ∑j:Axis,projector x i j*projector x j a=projector x i a:=by
  rw [project_one x i]
  have E:(∑j:Axis,coord x j*projector x j a)=0:=by
    calc
      _=∑j:Axis,projector x a j*coord x j:=by
        apply Finset.sum_congr rfl;intro j _;rw [projector_sym x j a,mul_comm]
      _=0:=projector_normal x a
  rw [E,mul_zero,sub_zero]
theorem projected_X (a b:Axis):projectedDerivative a (X b)=Pfield a b:=K_X a b
theorem eval_Pfield (x:Sphere) (i j:Axis):ev x (Pfield i j)=projector x i j:=by
  by_cases h:i=j <;>simp [Pfield,projector,ev,coord,h]
theorem frameDerivative (x:Sphere) (a j:Axis):
    ev x (projectedDerivative a (Pfield a j))=
      -projector x a a*coord x j-coord x a*projector x a j:=by
  have E:projectedDerivative a (Pfield a j)=
      -(Pfield a a*X j+X a*Pfield a j):=by
    unfold Pfield
    have K (f g:P):projectedDerivative a (f-g)=projectedDerivative a f-projectedDerivative a g:=by
      simp [projectedDerivative,scalarEuler,map_sub,mul_sub,Finset.sum_sub_distrib];ring
    rw [K,K_mul,projected_X,projected_X]
    have H:projectedDerivative a (if a=j then (1:P) else 0)=0:=by
      split_ifs <;>simp [projectedDerivative,scalarEuler]
    rw [H,zero_sub]
    rfl
  rw [E]
  simp only [ev,map_neg,map_add,map_mul,eval_X]
  change -(ev x (Pfield a a)*coord x j+coord x a*ev x (Pfield a j))=_
  rw [eval_Pfield,eval_Pfield]
  ring
theorem actual_frame_connection (x:Sphere) (a i:Axis):
    ∑j:Axis,projector x i j*ev x (projectedDerivative a (Pfield a j))=
      -coord x a*projector x i a:=by
  simp only [frameDerivative,mul_sub,mul_neg,Finset.sum_sub_distrib,←Finset.sum_neg_distrib]
  have E:(∑j:Axis,projector x i j*(-projector x a a*coord x j))=
      (-projector x a a)*(∑j:Axis,projector x i j*coord x j):=by
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;ring
  have F:(∑j:Axis,projector x i j*(coord x a*projector x a j))=
      coord x a*(∑j:Axis,projector x i j*projector x j a):=by
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;rw [projector_sym x a j];ring
  rw [E,F,projector_normal,projector_idempotent,mul_zero,zero_sub,neg_mul]
theorem frame_trace_zero (x:Sphere) (i:Axis):
    ∑a:Axis,∑j:Axis,projector x i j*ev x (projectedDerivative a (Pfield a j))=0:=by
  simp only [actual_frame_connection,neg_mul,Finset.sum_neg_distrib]
  have E:(∑a:Axis,coord x a*projector x i a)=∑a:Axis,projector x i a*coord x a:=by
    apply Finset.sum_congr rfl;intro a _;ring
  rw [E,projector_normal,neg_zero]
end D4FluxActualProjectedFrameTrace
#print axioms AdS4CFT3.D4FluxActualProjectedFrameTrace.frame_trace_zero
