import AdS4CFT3.D4FluxActualScalarProjectedTrace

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

theorem covariant_scalar_divergence {n:ℕ} {T:Field} (h:tensorTT n T) (j:Axis):
    ∑a:Axis,projectedDerivative a (T (a,j))=0:=by
  simp only [K_hom n (h.1 _).1,Finset.sum_sub_distrib]
  have E:(∑a:Axis,C (n:ℂ)*X a*T (a,j))=C (n:ℂ)*normal T j:=by
    unfold normal;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro a _;ring
  rw [E,h.2.2.2 j,mul_zero,sub_zero]
  exact harmonic_divergence h.1 h.2.2.2 j
theorem correction_trace_first {n:ℕ} {T:Field} (h:tensorTT n T) (i j:Axis):
    ∑a:Axis,projectedDerivative a (X i*T (a,j))=T (i,j):=by
  simp only [K_mul,K_X,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
  have E (a:Axis):(if a=i then (1:P) else 0)*T (a,j)=if a=i then T (i,j) else 0:=by
    split_ifs <;>subst_vars <;>simp
  have F:(∑a:Axis,X a*X i*T (a,j))=X i*normal T j:=by
    unfold normal;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro a _;ring
  simp only [E,Finset.sum_ite_eq',Finset.mem_univ,if_true,F,h.2.2.2 j,mul_zero,
    sub_zero,covariant_scalar_divergence h,add_zero]
theorem correction_trace_second {n:ℕ} {T:Field} (h:tensorTT n T) (i j:Axis):
    ∑a:Axis,projectedDerivative a (X j*T (i,a))=T (i,j):=by
  simp_rw [h.2.1 i]
  exact correction_trace_first h j i

def roughTrace (T:Field):Field:=fun ij=>∑a:Axis,projectedDerivative a (connection T a ij)
theorem rough_trace_formula {n:ℕ} {T:Field} (h:tensorTT n T) (i j:Axis):
    roughTrace T (i,j)= -C ((n:ℂ)*(2*n+7))*T (i,j)+C ((n:ℂ)*(n+1))*r2*T (i,j)+2*T (i,j):=by
  simp only [roughTrace,connection,K_add,Finset.sum_add_distrib,correction_trace_first h,correction_trace_second h,
    scalar_trace_K n (h.1 _).1,(h.1 _).2,zero_sub]
  ring

theorem physical_rough_eigen {n:ℕ} {T:Field} (h:tensorTT n T) (x:Sphere) (i j:Axis):
    -ev x (roughTrace T (i,j))=((n:ℂ)*(n+6)-2)*ev x (T (i,j)):=by
  rw [rough_trace_formula h]
  simp only [ev_neg,ev_add,ev_mul,ev_C,ev_r2,mul_one,ev_two]
  ring
theorem physical_rough_projected {n:ℕ} {T:Field} (h:tensorTT n T) (x:Sphere) (i j:Axis):
    -(∑b:Axis,∑c:Axis,projector x i b*projector x j c*ev x (roughTrace T (b,c)))=
      ((n:ℂ)*(n+6)-2)*ev x (T (i,j)):=by
  have E (b c:Axis):ev x (roughTrace T (b,c))= -((n:ℂ)*(n+6)-2)*ev x (T (b,c)):=by
    have F:=physical_rough_eigen h x b c
    linear_combination -F
  simp_rw [E]
  have W:(∑b:Axis,∑c:Axis,projector x i b*projector x j c*
    (-((n:ℂ)*(n+6)-2)*ev x (T (b,c))))=
    -((n:ℂ)*(n+6)-2)*(∑b:Axis,∑c:Axis,projector x i b*projector x j c*ev x (T (b,c))):=by
    simp only [Finset.mul_sum];apply Finset.sum_congr rfl;intro b _
    apply Finset.sum_congr rfl;intro c _;ring
  have N:(∑b:Axis,X b*T (b,j))=0:=h.2.2.2 j
  rw [W,project_both x T i j,N,tt_normal_second h i]
  have Z:(∑b:Axis,X b*∑c:Axis,X c*T (b,c))=0:=by
    simp [tt_normal_second h]
  rw [Z]
  simp [ev]
  ring

end D4FluxActualTensorRoughLaplacian
#print axioms AdS4CFT3.D4FluxActualTensorRoughLaplacian.physical_rough_projected
