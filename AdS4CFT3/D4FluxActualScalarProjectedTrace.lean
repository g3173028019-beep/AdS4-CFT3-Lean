import AdS4CFT3.D4FluxActualTensorIntrinsicConnection

/-! # Actual round TT rough Laplacian from both connection slots

Write K_a=∂_a−X_a Euler for the actual projected derivative.
Its scalar square traced over the eight Cartesian directions has
an exact polynomial identity; upon restriction to the sphere
this is the true scalar round Laplacian. On a tangential,
symmetric, divergence-free homogeneous two-tensor the two normal
connection corrections contribute exactly one copy of the tensor
each. The remaining connection on the directional frame has zero
trace, since Σ x_a K_a=0 on the unit sphere. Consequently the
actual rough Laplacian of the intrinsic tensor is
−[ℓ(ℓ+6)−2]T, with no extra external spin-two mass assumption.
The round Lichnerowicz shift is handled separately. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorRoughLaplacian
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
set_option maxHeartbeats 350000
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxActualTensorPolynomialTT
open D4FluxActualTensorIntrinsicConnection
open D4FluxActualHaarFormGradientAdjoint (projectedDerivative)
open D4FluxRaritaActualEulerHomogeneity (scalarEuler scalar_add)
open D4FluxActualAmbientFormEvaluation (scalarEuler_smul)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere)
open MvPolynomial

theorem euler_mul (f g:P):scalarEuler (f*g)=scalarEuler f*g+f*scalarEuler g:=by
  simp only [scalarEuler,pderiv_mul,mul_add,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
  have E:(∑a:Axis,X a*(pderiv a f*g))=∑a:Axis,X a*pderiv a f*g:=by
    apply Finset.sum_congr rfl;intro a _;ring
  have F:(∑a:Axis,X a*(f*pderiv a g))=∑a:Axis,f*(X a*pderiv a g):=by
    apply Finset.sum_congr rfl;intro a _;ring
  rw [E,F]
theorem euler_X (a:Axis):scalarEuler (X a)=X a:=by
  unfold scalarEuler
  rw [Finset.sum_eq_single a]
  · simp
  · intro i _ h;rw [pderiv_X_of_ne (Ne.symm h),mul_zero]
  · simp
theorem euler_sub (f g:P):scalarEuler (f-g)=scalarEuler f-scalarEuler g:=by
  simp [scalarEuler,map_sub,mul_sub,Finset.sum_sub_distrib]
theorem K_mul (a:Axis) (f g:P):projectedDerivative a (f*g)=projectedDerivative a f*g+
    f*projectedDerivative a g:=by
  rw [projectedDerivative,projectedDerivative,projectedDerivative,pderiv_mul,euler_mul]
  ring
theorem K_add (a:Axis) (f g:P):projectedDerivative a (f+g)=projectedDerivative a f+
    projectedDerivative a g:=by
  simp [projectedDerivative,map_add,scalar_add,mul_add];ring
theorem K_X (a i:Axis):projectedDerivative a (X i)=(if a=i then 1 else 0)-X a*X i:=by
  simp [projectedDerivative,euler_X,pderiv_X,Pi.single_apply,eq_comm]
theorem K_hom (n:ℕ) {f:P} (h:scalarEuler f=(n:ℂ) • f) (a:Axis):
    projectedDerivative a f=pderiv a f-C (n:ℂ)*X a*f:=by
  rw [projectedDerivative,h,smul_eq_C_mul]
  ring
theorem K_square_hom (n:ℕ) {f:P} (h:scalarEuler f=(n:ℂ) • f) (a:Axis):
    projectedDerivative a (projectedDerivative a f)=pderiv a (pderiv a f)-C (n:ℂ)*f-
      C (2*(n:ℂ)-1)*X a*pderiv a f+C ((n:ℂ)*(n+1))*X a*X a*f:=by
  have E:=scalarEuler_hom_derivative h a
  have H:projectedDerivative a f=pderiv a f-C (n:ℂ)*(X a*f):=by rw [K_hom n h];ring
  have Ksub (u v:P):projectedDerivative a (u-v)=projectedDerivative a u-projectedDerivative a v:=by
    simp only [projectedDerivative,map_sub,euler_sub,mul_sub];ring
  have KC (r:ℂ) (u:P):projectedDerivative a (C r*u)=C r*projectedDerivative a u:=by
    have F:scalarEuler (C r*u)=C r*scalarEuler u:=by
      rw [←smul_eq_C_mul,scalarEuler_smul,smul_eq_C_mul]
    simp only [projectedDerivative,pderiv_C_mul,F]
    ring
  conv_lhs => rw [H,Ksub,KC,K_mul,K_X,if_pos rfl,H]
  rw [show projectedDerivative a (pderiv a f)=pderiv a (pderiv a f)-
      X a*C ((n:ℂ)-1)*pderiv a f by rw [projectedDerivative,E,smul_eq_C_mul];ring]
  simp only [map_add,map_sub,map_one,map_mul,map_ofNat]
  ring
theorem scalar_trace_K (n:ℕ) {f:P} (h:scalarEuler f=(n:ℂ) • f):
    ∑a:Axis,projectedDerivative a (projectedDerivative a f)=
    scalarLap f-C ((n:ℂ)*(2*n+7))*f+C ((n:ℂ)*(n+1))*r2*f:=by
  simp only [K_square_hom n h,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,scalarLap_apply]
  have E:(∑a:Axis,C (2*(n:ℂ)-1)*X a*pderiv a f)=C (2*(n:ℂ)-1)*scalarEuler f:=by
    unfold scalarEuler;rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro a _;ring
  have F:(∑a:Axis,C ((n:ℂ)*(n+1))*X a*X a*f)=C ((n:ℂ)*(n+1))*r2*f:=by
    unfold r2;rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro a _;ring
  rw [E,F,h,smul_eq_C_mul]
  simp only [map_add,map_sub,map_one,map_mul,map_ofNat]
  ring

theorem K_trace_on_sphere (x:Sphere) (f:P):ev x (∑a:Axis,X a*projectedDerivative a f)=0:=by
  have E:(∑a:Axis,X a*projectedDerivative a f)=scalarEuler f-r2*scalarEuler f:=by
    simp only [projectedDerivative,mul_sub,Finset.sum_sub_distrib]
    change scalarEuler f-(∑a:Axis,X a*(X a*scalarEuler f))=_
    rw [r2,Finset.sum_mul]
    have H:(∑a:Axis,X a*(X a*scalarEuler f))=∑a:Axis,X a*X a*scalarEuler f:=by
      apply Finset.sum_congr rfl;intro a _;ring
    rw [H]
  rw [E]
  simp only [ev_sub,ev_mul,ev_r2,one_mul,sub_self]

end D4FluxActualTensorRoughLaplacian
