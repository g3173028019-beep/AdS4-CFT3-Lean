import AdS4CFT3.MonopoleIndex
import AdS4CFT3.MagneticHorizon
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
/-! The unit Hopf connection and its actual exterior derivative.  With
hypersurface orientation at the north pole K the real curvature is
−area/(2R²), so the Chern–Weil number of d+i p θ is precisely the
previously derived chiral index. -/
noncomputable section
namespace AdS4CFT3.MonopoleCurvature
open OneLoop.Frame OneLoop.MatrixModes MonopoleHopf MonopoleFibration MonopoleWeakCharge
open scoped Quaternion RealInnerProductSpace
def theta:H→L[ℝ](H [⋀^Fin 1]→L[ℝ] ℝ):=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=H) (F:=ℝ) (0:Fin 1)).toLinearIsometry.toContinuousLinearMap.comp
    ((innerSL ℝ).comp ((ContinuousLinearMap.mul ℝ H).flip K))
theorem theta_apply (q v:H):theta q ![v]=inner ℝ (frame 2 q) v:=rfl
theorem connection (q:S3) (i:Fin 3):theta q.val ![frame i q.val]=if i=2 then 1 else 0:=by
  rw [theta_apply,frame_orthonormal (unit q)];simp [eq_comm]
theorem invariant (q v:H) (g:Circle):theta (q*fiber g) ![v*fiber g]=theta q ![v]:=by
  rw [theta_apply,theta_apply]
  have h:frame 2 (q*fiber g)=frame 2 q*fiber g:=by unfold frame;rw [mul_assoc,commutes,←mul_assoc]
  rw [h];exact (MonopoleWeakCharge.rotation g).inner_map_map (frame 2 q) v
theorem exterior (q u v:H):extDeriv theta q ![u,v]=
    inner ℝ (frame 2 u) v-inner ℝ (frame 2 v) u:=by
  rw [extDeriv,theta.hasFDerivAt.fderiv,ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,zero_lt_one,if_true,pow_zero,pow_one,one_smul,neg_smul]
  change inner ℝ (frame 2 u) v+ -(inner ℝ (frame 2 v) u)=_
  ring
private theorem horizontal_axes (q:H):frame 2 (frame 0 q)= -frame 1 q ∧ frame 2 (frame 1 q)=frame 0 q ∧ frame 2 (frame 2 q)= -q:=by
  have a:axis 0*K= -axis 1:=by ext <;>norm_num [axis,K,Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul]
  have b:axis 1*K=axis 0:=by ext <;>norm_num [axis,K,Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul]
  have c:K*K= -1:=by ext <;>norm_num [axis,K,Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul]
  unfold frame;simp only [mul_assoc,a,b,c,mul_neg,mul_neg_one];simp
theorem horizontal (q:S3):extDeriv theta q.val ![frame 0 q.val,frame 1 q.val]= -2:=by
  rw [exterior,(horizontal_axes _).1,(horizontal_axes _).2.1,inner_neg_left,frame_orthonormal (unit q),frame_orthonormal (unit q)]
  norm_num
theorem vertical (q:S3) (i:Fin 3):extDeriv theta q.val ![frame 2 q.val,frame i q.val]=0:=by
  rw [exterior,(horizontal_axes _).2.2,inner_neg_left,frame_tangent];fin_cases i <;> dsimp only
  · change -0-inner ℝ (frame 2 (frame 0 q.val)) (frame 2 q.val)=0
    rw [(horizontal_axes _).1,inner_neg_left,frame_orthonormal (unit q)];norm_num
  · change -0-inner ℝ (frame 2 (frame 1 q.val)) (frame 2 q.val)=0
    rw [(horizontal_axes _).2.1,frame_orthonormal (unit q)];norm_num
  · change -0-inner ℝ (frame 2 (frame 2 q.val)) (frame 2 q.val)=0
    rw [(horizontal_axes _).2.2,inner_neg_left,frame_tangent];norm_num

/-- For a unit imaginary quaternion n, multiplication by n rotates
its oriented tangent plane through +π/2. The R² rescales the unit metric. -/
def baseArea (R:ℝ) (n u v:H):ℝ:=R^2*inner ℝ (n*u) v
def dHopf (q:H) (i:Fin 3):H:=q*(axis i*K-K*axis i)*star q
theorem horizontal_area (q:S3) (R:ℝ):
    baseArea R (hopf q.val) (dHopf q.val 0) (dHopf q.val 1)=4*R^2:=by
  have kj:K*axis 1= -axis 0:=by ext <;>norm_num [axis,K,Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul]
  have rot:hopf q.val*hopf_i q.val 1= -(hopf_i q.val 0):=by
    change (q.val*K*star q.val)*(q.val*axis 1*star q.val)= -(q.val*axis 0*star q.val)
    calc
      _=q.val*K*(star q.val*q.val)*axis 1*star q.val:=by noncomm_ring
      _=_:=by rw [(unit_star (unit q)).2,mul_one,mul_assoc q.val K,kj,mul_neg,neg_mul]
  have N:‖hopf_i q.val 0‖=1:=by simp [hopf_i,norm_mul,norm_axis,unit q]
  change baseArea R _ _ _=_
  unfold dHopf;rw [baseArea,(tangent_images q.val).1,(tangent_images q.val).2.1,mul_smul_comm,rot,real_inner_smul_left,real_inner_smul_right,inner_neg_left,real_inner_self_eq_norm_sq,N];ring
def density (R:ℝ):ℝ:= -1/(2*R^2)
theorem proportional (q:S3) {R:ℝ} (h:R≠0):
    extDeriv theta q.val ![frame 0 q.val,frame 1 q.val]=density R*baseArea R (hopf q.val) (dHopf q.val 0) (dHopf q.val 1):=by
  rw [horizontal,horizontal_area,density];field_simp;ring
def firstChern (p:ℤ) (R:ℝ):ℝ:= -(p:ℝ)/(2*Real.pi)*density R*Twisted.sphereArea (R^2)
theorem chern (p:ℤ) {R:ℝ} (h:R≠0):firstChern p R=(p:ℝ):=by
  rw [firstChern,Twisted.sphere_area (sq_nonneg _),density];field_simp [Real.pi_ne_zero,h];ring
theorem index_equals_flux (p:ℤ) {R:ℝ} (h:R≠0):
    (MonopoleIndex.mPlus p:ℝ)-MonopoleIndex.mMinus p=firstChern p R:=by
  rw [chern p h];exact_mod_cast MonopoleIndex.chiral_index p
end AdS4CFT3.MonopoleCurvature
#print axioms AdS4CFT3.MonopoleCurvature.horizontal_area
#print axioms AdS4CFT3.MonopoleCurvature.index_equals_flux
