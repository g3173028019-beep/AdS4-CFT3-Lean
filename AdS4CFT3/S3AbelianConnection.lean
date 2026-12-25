import AdS4CFT3.S3GlobalPrimitive
import AdS4CFT3.S3ChiralFixed
/-! # Flat U(1) KWY frame connections give tangent-closed real one-forms
The Cartan connection evaluated against the true orthonormal quaternion frame
is extended to an ambient smooth 1-form and then restricted to S³. -/
noncomputable section
namespace AdS4CFT3.OneLoop.SphereGauge
open AdS4CFT3.OneLoop.Frame AdS4CFT3.OneLoop.BPS AdS4CFT3.OneLoop.RadialGauge AdS4CFT3.OneLoop.MatrixModes
open Set Filter Metric Complex
open scoped Quaternion InnerProductSpace ContDiff Topology Matrix
def component (A:Connection 1)(i:Fin 3)(q:H):ℝ:=((A i 0 0).val q).im
def oneForm (A:Connection 1)(q:H):H→L[ℝ]ℝ := innerSL ℝ (∑i:Fin 3,component A i q • frame i q)
theorem c_smooth (A:Connection 1)(i:Fin 3):ContDiff ℝ ∞ (component A i):=
  Complex.imCLM.contDiff.comp (sc (A i 0 0))
set_option backward.isDefEq.respectTransparency false in
theorem form_smooth (A:Connection 1):ContDiff ℝ ∞ (oneForm A):=by
  let inn:H→L[ℝ]H→L[ℝ]ℝ:=innerSL ℝ
  have hs:ContDiff ℝ ∞ (fun q:H=>∑i:Fin 3,component A i q • frame i q):=by
    apply ContDiff.sum;intro i _;exact (c_smooth A i).smul (frameCL i).contDiff
  have hk:ContDiff ℝ ∞ inn:=ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=H) (F:=H→L[ℝ]ℝ) (n:=∞) inn
  exact hk.comp hs
theorem form_frame (A:Connection 1)(q:H)(i:Fin 3):
    oneForm A q (frame i q)=‖q‖^2*component A i q := by
  simp [oneForm,innerSL_apply_apply,sum_inner,real_inner_smul_left,frame_orthogonal,
    Quaternion.normSq_eq_norm_mul_self,mul_ite,pow_two];ring
private theorem normSq_tan (q:H)(i:Fin 3):
    fderiv ℝ (fun q:H=>‖q‖^2) q (frame i q)=0 := by
  have hh:=(hasFDerivAt_id q).norm_sq.fderiv
  change fderiv ℝ (fun q:H=>‖q‖^2) q=_ at hh
  rw [hh,two_smul]
  change inner ℝ q (frame i q)+inner ℝ q (frame i q)=0
  simp [frame_tangent]
private theorem coeff_deriv (A:Connection 1){q:H}(hq:‖q‖=1)(i j:Fin 3):
    fderiv ℝ (fun y=>oneForm A y (frame j y)) q (frame i q)=fderiv ℝ (component A j) q (frame i q) := by
  simp_rw [form_frame]
  rw [fderiv_fun_mul ((contDiff_norm_sq (n:=2) ℝ).differentiable (by norm_num) q) ((c_smooth A j).differentiable (by simp) q)]
  change ‖q‖^2*(fderiv ℝ (component A j) q (frame i q))+
    component A j q*(fderiv ℝ (fun q:H=>‖q‖^2) q (frame i q))=_
  rw [normSq_tan,hq];ring
private theorem differentiate_coframe (A:Connection 1){q:H}(hq:‖q‖=1)(i j:Fin 3):
    extD (oneForm A) q (frame i q) (frame j q)=
    fderiv ℝ (component A j) q (frame i q)-fderiv ℝ (component A i) q (frame j q)-
      (∑k:Fin 3,(2*eps i j k)*component A k q) := by
  have p (i j:Fin 3):fderiv ℝ (component A j) q (frame i q)=
      oneForm A q (fderiv ℝ (frame j) q (frame i q))+ fderiv ℝ (oneForm A) q (frame i q) (frame j q):=by
    rw [←coeff_deriv A hq i j]
    have h:=((form_smooth A).differentiable (by simp) q).hasFDerivAt.clm_apply (frameCL j).hasFDerivAt
    rw [frame_fderiv]
    exact congrArg (fun L:H→L[ℝ]ℝ=>L (frame i q)) h.fderiv
  have hb:=congrArg (oneForm A q) (frame_lie_bracket i j q)
  simp only [VectorField.lieBracket,map_sub,map_sum,map_smul,form_frame,hq,one_pow,one_mul,smul_eq_mul] at hb
  unfold extD;rw [p i j,p j i];linarith
private theorem im_dv (A:Connection 1)(q:H)(i j:Fin 3) :
    fderiv ℝ (component A j) q (frame i q)=((dv i (A j 0 0)).val q).im := by
  have hh:=Complex.imCLM.hasFDerivAt.comp q ((sc (A j 0 0)).differentiable (by simp) q).hasFDerivAt
  exact congrArg (fun L:H→L[ℝ]ℝ=>L (frame i q)) hh.fderiv
private theorem cyclic_flat (A:Connection 1)(q:H)(i j k:Fin 3)(h:evalM q (F A i j k)=0):
    fderiv ℝ (component A k) q (frame j q)-fderiv ℝ (component A j) q (frame k q)-2*component A i q=0 := by
  have hh:=congrArg (fun X:CM 1=>(X 0 0).im) h
  rw [im_dv,im_dv]
  change (((dv j (A k 0 0)).val q-(dv k (A j 0 0)).val q-
    ((A i 0 0).val q+(A i 0 0).val q))+
    (evalM q (bracket (A j) (A k))) 0 0).im=0 at hh
  have hz:(evalM q (bracket (A j) (A k))) 0 0=0:=by
    simp [bracket,Matrix.mul_apply,mul_comm]
  rw [hz,add_zero] at hh
  simp only [Complex.sub_im,Complex.add_im] at hh
  unfold component;linarith
private theorem extD_basis_zero (A:Connection 1)(h:∀(i:Fin 3)(q:S3),evalM q.val (magnetic A i)=0)
    {q:H}(hq:‖q‖=1)(i j:Fin 3):extD (oneForm A) q (frame i q) (frame j q)=0:=by
  let q':S3:=⟨q,mem_sphere_zero_iff_norm.mpr hq⟩
  have h0:=cyclic_flat A q 0 1 2 (h 0 q')
  have h1:=cyclic_flat A q 1 2 0 (h 1 q')
  have h2:=cyclic_flat A q 2 0 1 (h 2 q')
  rw [differentiate_coframe A hq]
  fin_cases i <;> fin_cases j <;> simp [eps,Fin.sum_univ_three] <;> linarith
theorem flat_form_closed (A:Connection 1)(h:∀(i:Fin 3)(q:S3),evalM q.val (magnetic A i)=0):
    ClosedOnSphere (oneForm A) := by
  intro q v w hq hv hw
  obtain ⟨a,ha⟩:=tangent_span hq hv
  obtain ⟨b,hb⟩:=tangent_span hq hw
  let D:=fderiv ℝ (oneForm A) q-(fderiv ℝ (oneForm A) q).flip
  have hd:∀i j,D (frame i q) (frame j q)=0:=extD_basis_zero A h hq
  have h1(i:Fin 3):D (frame i q) w=0:=by rw [hb,map_sum];simp [map_smul,hd]
  change D.flip w v=0
  rw [ha,map_sum];simp [map_smul,ContinuousLinearMap.flip_apply,h1]
#print axioms form_frame
#print axioms flat_form_closed
end AdS4CFT3.OneLoop.SphereGauge
