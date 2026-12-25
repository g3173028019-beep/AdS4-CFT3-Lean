import AdS4CFT3.D4FluxActualScalarProjectedTrace

/-! # Explicit lowest nonzero TT angular tensor from two orthogonal null covectors

Choose two mutually orthogonal isotropic complex covectors
u=(1,i,0,0,...) and v=(0,0,1,i,0,...).
The angular vector polynomial A_i=u_i(v·x)−v_i(u·x)
is tangent to every ambient radial ray. Its tensor square
A_iA_j has zero trace because the span of u,v is totally
isotropic. Its Cartesian second-derivative contractions
vanish for the same reason, so it is a genuine homogeneous
degree-two TT harmonic. It is nonzero on the actual unit
sphere (at the third coordinate pole). This gives a
concrete first physical tensor harmonic, independently of
the pending general algebraic Weyl rank calculation. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorNullHighestMode
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
open D4FluxActualTensorRoughLaplacian (euler_mul euler_sub)
open D4FluxActualAmbientFormEvaluation (scalarEuler_smul)
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxActualTensorPolynomialTT
open D4FluxRaritaActualEulerHomogeneity (scalarEuler scalar_add)
open MvPolynomial

def u (a:Axis):ℂ:=if a=0 then 1 else if a=1 then Complex.I else 0
def v (a:Axis):ℂ:=if a=2 then 1 else if a=3 then Complex.I else 0
theorem u_null:∑a:Axis,u a*u a=0:=by simp [u,Fin.sum_univ_succ,Fin.ofNat,Complex.I_mul_I]
theorem v_null:∑a:Axis,v a*v a=0:=by simp [v,Fin.sum_univ_succ,Fin.ofNat,Complex.I_mul_I]
theorem uv_null:∑a:Axis,u a*v a=0:=by simp [u,v,Fin.sum_univ_succ,Fin.ofNat]
theorem vu_null:∑a:Axis,v a*u a=0:=by simpa only [mul_comm] using uv_null
def linear (w:Axis→ℂ):P:=∑a:Axis,C (w a)*X a
theorem linear_derivative (w:Axis→ℂ) (a:Axis):pderiv a (linear w)=C (w a):=by
  simp only [linear,map_sum,pderiv_C_mul,pderiv_X,Pi.single_apply]
  have E (i:Axis):C (w i)*(if i=a then (1:P) else 0)=if i=a then C (w a) else 0:=by
    split_ifs <;>subst_vars <;>simp
  simp only [E,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
theorem linear_euler (w:Axis→ℂ):scalarEuler (linear w)=linear w:=by
  unfold scalarEuler
  simp only [linear_derivative]
  unfold linear
  apply Finset.sum_congr rfl;intro i _;ring
def A (i:Axis):P:=C (u i)*linear v-C (v i)*linear u
def wave:Field:=fun ij=>A ij.1*A ij.2
theorem A_derivative (i a:Axis):pderiv a (A i)=C (u i*v a-v i*u a):=by
  simp [A,map_sub,pderiv_C_mul,linear_derivative,map_mul]
theorem A_euler (i:Axis):scalarEuler (A i)=A i:=by
  have E (w:Axis→ℂ) (r:ℂ):scalarEuler (C r*linear w)=C r*linear w:=by
    rw [←smul_eq_C_mul,scalarEuler_smul,linear_euler,smul_eq_C_mul]
  rw [A,euler_sub,E,E]
theorem wave_euler (ij:Axis×Axis):scalarEuler (wave ij)=(2:ℂ) • wave ij:=by
  rw [wave,euler_mul,A_euler,A_euler,two_smul]
theorem A_normal:∑i:Axis,X i*A i=0:=by
  have F (w:Axis→ℂ) (g:P):(∑i:Axis,X i*(C (w i)*g))=linear w*g:=by
    rw [linear,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro i _;ring
  simp only [A,mul_sub,Finset.sum_sub_distrib,F]
  ring
theorem wave_normal (j:Axis):normal wave j=0:=by
  unfold normal wave
  simp only [←mul_assoc,←Finset.sum_mul,A_normal,zero_mul]
theorem quadratic_expansion (i:Axis):
    A i*A i=C (u i*u i)*(linear v)^2-
      C (2*u i*v i)*linear u*linear v+C (v i*v i)*(linear u)^2:=by
  simp only [A,map_mul,map_ofNat];ring
theorem wave_trace:traceField wave=0:=by
  simp only [traceField,wave,quadratic_expansion,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ←Finset.sum_mul,←map_sum]
  rw [u_null,v_null,show (∑i:Axis,2*u i*v i)=2*(∑i:Axis,u i*v i) by
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring,uv_null]
  simp
theorem derivative_pair (i j:Axis):
    ∑a:Axis,pderiv a (A i)*pderiv a (A j)=0:=by
  simp only [A_derivative,←map_mul,←map_sum]
  have E:(∑a:Axis,(u i*v a-v i*u a)*(u j*v a-v j*u a))=
    u i*u j*(∑a:Axis,v a*v a)-u i*v j*(∑a:Axis,v a*u a)-
    v i*u j*(∑a:Axis,u a*v a)+v i*v j*(∑a:Axis,u a*u a):=by
    simp only [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro a _;ring
  rw [E,u_null,v_null,uv_null,vu_null]
  simp
theorem wave_lap (i j:Axis):scalarLap (wave (i,j))=0:=by
  simp only [scalarLap_apply,wave,pderiv_mul,map_add,A_derivative,pderiv_C,zero_mul,mul_zero,zero_add,
    add_zero,Finset.sum_add_distrib]
  have E:=derivative_pair i j
  simp only [A_derivative] at E
  -- The two cross derivatives are the same scalar product.
  rw [show (∑a:Axis,C (u i*v a-v i*u a)*C (u j*v a-v j*u a))=0 from E]
  simp [E]
theorem actual_mode:tensorTT 2 wave:=by
  refine ⟨?_,?_,wave_trace,wave_normal⟩
  · rintro ⟨i,j⟩;exact ⟨wave_euler _,wave_lap i j⟩
  · intro i j;exact mul_comm _ _
def pole (a:Axis):ℂ:=if a=2 then 1 else 0
theorem wave_nonzero:wave≠0:=by
  intro h
  have E:=congrArg (fun T:Field=>eval pole (T (0,0))) h
  simp [wave,A,linear,u,v,pole,map_sum,map_mul,Fin.sum_univ_succ,Fin.ofNat] at E
end D4FluxActualTensorNullHighestMode
#print axioms AdS4CFT3.D4FluxActualTensorNullHighestMode.actual_mode
