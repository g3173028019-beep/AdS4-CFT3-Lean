import AdS4CFT3.S3SkewFrame
import Mathlib.Analysis.Calculus.ParametricIntegral
/-! # Quaternion flow, Haar divergence theorem and the smooth differential ring on S³
The exact right-quaternion isometries generate the actual frame. Invariance of
area and differentiation under a uniformly bounded compact integral show that
a smooth frame derivative integrates to zero, not merely on polynomial tests. -/
noncomputable section
namespace AdS4CFT3.OneLoop.BPS
open AdS4CFT3.OneLoop.Frame AdS4CFT3.OneLoop.MatrixModes AdS4CFT3.SphereInvariance
open MeasureTheory Set Filter
open scoped Topology Quaternion ContDiff
local instance : MeasurableSpace H:=borel H
local instance : BorelSpace H:=⟨rfl⟩
def alg : StarSubalgebra ℂ (H→ℂ) where
  carrier:={f|ContDiff ℝ ∞ f}
  algebraMap_mem' z:=by change ContDiff ℝ ∞ (fun _:H=>z);exact contDiff_const
  add_mem' {f g} hf hg:=by change ContDiff ℝ ∞ f at hf;change ContDiff ℝ ∞ g at hg;change ContDiff ℝ ∞ (fun x=>f x+g x);exact hf.add hg
  mul_mem' {f g} hf hg:=by change ContDiff ℝ ∞ f at hf;change ContDiff ℝ ∞ g at hg;change ContDiff ℝ ∞ (fun x=>f x*g x);exact hf.mul hg
  one_mem':=by change ContDiff ℝ ∞ (fun _:H=>(1:ℂ));exact contDiff_const
  zero_mem':=by change ContDiff ℝ ∞ (fun _:H=>(0:ℂ));exact contDiff_const
  star_mem' {f} hf:=by
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ (fun q=>Complex.conjCLE (f q))
    exact Complex.conjCLE.contDiff.comp hf
abbrev Sm:=alg
theorem sc (f:Sm):ContDiff ℝ ∞ f.val:=f.property
def frameCL (i:Fin 3): H→L[ℝ]H:=(ContinuousLinearMap.mul ℝ H).flip (axis i)
theorem e_smooth (i:Fin 3) {f:H→ℂ} (hf:ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (E i f):=
  (hf.fderiv_right (by simp)).clm_apply (frameCL i).contDiff
def dv (i:Fin 3):Sm→+Sm where
  toFun f:=⟨E i f.val,e_smooth i (sc f)⟩
  map_zero':=by ext x;simp [E]
  map_add' f g:=by
    ext q
    change fderiv ℝ (fun x=> f.val x+g.val x) q (frame i q)=_
    rw [fderiv_fun_add ((sc f).differentiable (by simp) q) ((sc g).differentiable (by simp) q)]
    rfl
theorem dv_mul (i:Fin 3) (f g:Sm) : dv i (f*g)=dv i f*g+f*dv i g := by
  ext q
  change fderiv ℝ (fun x=>f.val x*g.val x) q (frame i q)=_
  rw [fderiv_fun_mul ((sc f).differentiable (by simp) q) ((sc g).differentiable (by simp) q)]
  change f.val q*E i g.val q+g.val q*E i f.val q=E i f.val q*g.val q+f.val q*E i g.val q
  ring
theorem cyclic_dv (f:Sm) : dv 0 (dv 1 f)-dv 1 (dv 0 f)=dv 2 f+dv 2 f ∧
    dv 1 (dv 2 f)-dv 2 (dv 1 f)=dv 0 f+dv 0 f ∧
    dv 2 (dv 0 f)-dv 0 (dv 2 f)=dv 1 f+dv 1 f := by
  have hh (i j:Fin 3) (q:H) := VectorField.fderiv_apply_lieBracket (sc f).contDiffAt
    (by simp : minSmoothness ℝ 2≤(∞:ℕ∞ω))
    ((frameCL i).differentiableAt (x:=q)) ((frameCL j).differentiableAt (x:=q))
  have H0 (i j:Fin 3) (q:H) : E i (E j f.val) q-E j (E i f.val) q=
      fderiv ℝ f.val q (∑k:Fin 3,(2*eps i j k) • frame k q) := by
    rw [←frame_lie_bracket];exact (hh i j q).symm
  refine ⟨?_,?_,?_⟩ <;> ext q
  · exact (H0 0 1 q).trans (by simp [eps,Fin.sum_univ_three,two_smul];rfl)
  · exact (H0 1 2 q).trans (by simp [eps,Fin.sum_univ_three,two_smul];rfl)
  · exact (H0 2 0 q).trans (by simp [eps,Fin.sum_univ_three,two_smul];rfl)
def rotor (i:Fin 3)(t:ℝ):H:=Real.cos t • (1:H)+Real.sin t • axis i
theorem norm_rotor (i:Fin 3) (t:ℝ):‖rotor i t‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [pow_two ‖rotor i t‖,←Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_def']
  fin_cases i <;> simpa [rotor,axis,pow_two] using Real.cos_sq_add_sin_sq t
private theorem axis_sq (i:Fin 3) : axis i*axis i=(-1:H) := by
  fin_cases i <;> ext <;> norm_num [axis,Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul]
theorem rotor_deriv (i:Fin 3) (t:ℝ): HasDerivAt (rotor i) (rotor i t*axis i) t := by
  have h:=((Real.hasDerivAt_cos t).smul_const (1:H)).add ((Real.hasDerivAt_sin t).smul_const (axis i))
  have he:rotor i t*axis i=(-Real.sin t) • (1:H)+Real.cos t • axis i:=by
    simp only [rotor,add_mul,smul_mul_assoc,one_mul,axis_sq,smul_neg,neg_smul];abel
  rw [he];exact h
def rightRotation (i:Fin 3) (t:ℝ):H≃ₗᵢ[ℝ]H where
  toLinearEquiv:=
    { toFun:=fun q=>q*rotor i t
      invFun:=fun q=>q*(rotor i t)⁻¹
      map_add':=fun _ _=>add_mul ..
      map_smul':=fun _ _=>smul_mul_assoc ..
      left_inv:=fun q=>by have h:rotor i t≠0:=norm_ne_zero_iff.mp (by rw [norm_rotor];norm_num)
                          simp [mul_assoc,h]
      right_inv:=fun q=>by have h:rotor i t≠0:=norm_ne_zero_iff.mp (by rw [norm_rotor];norm_num)
                           simp [mul_assoc,h] }
  norm_map':=fun q=>by simp [norm_mul,norm_rotor]
private theorem flow_deriv (i:Fin 3) (q:H) (t:ℝ) :
    HasDerivAt (fun s=>q*rotor i s) (frame i (q*rotor i t)) t := by
  have h:=(ContinuousLinearMap.mul ℝ H q).hasFDerivAt.comp_hasDerivAt t (rotor_deriv i t)
  change HasDerivAt (fun s=>q*rotor i s) (q*(rotor i t*axis i)) t at h
  simpa only [frame,mul_assoc] using h
theorem integral_frame_zero (i:Fin 3) (f:Sm) : (∫q:S3,E i f.val q.val ∂area)=0 := by
  let F(t:ℝ)(q:S3):=f.val (q.val*rotor i t)
  let G(t:ℝ)(q:S3):=E i f.val (q.val*rotor i t)
  have hc (t:ℝ):Continuous (F t):=(sc f).continuous.comp (continuous_subtypeVal.mul continuous_const)
  have hg (t:ℝ):Continuous (G t):=(e_smooth i (sc f)).continuous.comp (continuous_subtypeVal.mul continuous_const)
  have hz (q:S3):G 0 q=E i f.val q.val:=by simp [G,rotor]
  obtain ⟨M,hM⟩:= (isCompact_sphere (0:H) 1).exists_bound_of_continuousOn (e_smooth i (sc f)).continuous.continuousOn
  have hd:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=G) (μ:=area)
    (x₀:=(0:ℝ)) (bound:=fun _=>M) (s:=Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun t=>(hc t).aestronglyMeasurable)
    ((hc 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (hg 0).aestronglyMeasurable
    (Filter.Eventually.of_forall fun q t _=>hM (q.val*rotor i t)
      (mem_sphere_zero_iff_norm.mpr (by rw [norm_mul,norm_rotor,mem_sphere_zero_iff_norm.mp q.property,one_mul])))
    (integrable_const M) (Filter.Eventually.of_forall fun q t _=>
      ((sc f).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (flow_deriv i q.val t))
  have he (t:ℝ) : (∫q:S3,F t q ∂area) = ∫q:S3,f.val q.val ∂area :=
    (angular_preserving (rightRotation i t)).integral_comp (onSphere (rightRotation i t)).measurableEmbedding (fun q:S3=>f.val q.val)
  have HH:=hd.2
  rw [show (fun t:ℝ=>∫q:S3,F t q ∂area)=fun _=>∫q:S3,f.val q.val ∂area from funext he] at HH
  simpa only [hz] using HH.unique (hasDerivAt_const _ _)
#print axioms cyclic_dv
#print axioms integral_frame_zero
end AdS4CFT3.OneLoop.BPS
