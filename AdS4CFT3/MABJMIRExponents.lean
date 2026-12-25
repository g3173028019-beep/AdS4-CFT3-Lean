import AdS4CFT3.MABJMBPS
/-! Actual linearization of both real symmetric BPS equations at
Warner's IR vacuum. The dimensionless Jacobian is normalized by the
actual AdS inverse radius. The eigenvalues are derived from the
potential's explicit supersymmetric functions. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Matrix
open scoped Matrix

def w0:ℝ:=warpSlope warner (1/3)
def jt:ℝ:= -(1-warner^2)/2*(3*K warner*(1+warner))
def jx:ℝ:= -(1-warner^2)/2*(3/2*K warner*(1-warner)^3)
def kt:ℝ:=2/3*(-6*K warner*(1+warner))
def flowJac : Matrix (Fin 2) (Fin 2) ℝ:=!![jt,jx;kt,0]
def normalizedJac : Matrix (Fin 2) (Fin 2) ℝ:=w0⁻¹ • flowJac

theorem IR_flow_derivatives :
    HasDerivAt (fun t=>flowT t (1/3)) jt warner ∧
    HasDerivAt (flowT warner) jx (1/3) ∧
    HasDerivAt (fun t=>flowX t (1/3)) kt warner ∧
    HasDerivAt (flowX warner) 0 (1/3):=by
  refine ⟨?_,?_,?_,?_⟩
  · have A:=(((hasDerivAt_id' warner).pow 2).const_sub 1).neg.div_const 2
    have D:=A.fun_mul F_t_IR_derivative
    rw [superpotential_zero_factors.1,mul_zero,zero_add] at D
    unfold flowT jt
    convert D using 1
    funext t
    change -(1-t^2)*F t (1/3)/2= -(1-t^2)/2*F t (1/3)
    ring
  · unfold flowT jx
    convert F_X_IR_derivative.const_mul (-(1-warner^2)/2) using 1
    funext X;ring
  · unfold flowX kt
    convert H_t_IR_derivative.const_mul (2/3) using 1
    funext t;ring
  · unfold flowX
    rw [superpotential_zero_factors.2]
    convert ((hasDerivAt_id' (1/3:ℝ)).const_mul 2).mul_const 0 using 1 <;>ring

theorem warp_IR_eq:w0=K warner*(1-warner^3):=by
  have t:=warner_poly
  have t1:=congrArg (fun x:ℝ=>x*warner) t
  have H0:2*(warner^3-1)+(1-warner)^3=0:=by nlinarith
  unfold w0 warpSlope W
  norm_num
  ring_nf
  nlinarith [congrArg (fun x:ℝ=>K warner*x) H0]

theorem w0_positive:0<w0:=by
  have h:=warner_range
  have p:0<1-warner^2:=by nlinarith [mul_pos (show 0<1+warner by linarith [h.1]) (show 0<1-warner by linarith [h.2])]
  have k:0<K warner:=by unfold K;positivity
  rw [warp_IR_eq]
  exact mul_pos k (by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg warner) h.2.le])

theorem jt_normalized:jt/w0= -1:=by
  have t:=warner_poly
  have t1:=congrArg (fun x:ℝ=>x*warner) t
  unfold jt
  apply (div_eq_iff w0_positive.ne').mpr
  rw [warp_IR_eq]
  nlinarith [congrArg (fun x:ℝ=>K warner*x) t,congrArg (fun x:ℝ=>K warner*x) t1]

theorem cross_normalized:jx*kt/w0^2=4:=by
  have w:=warner_poly
  have t2:warner^2= -4*warner-1:=by linarith
  have t3:warner^3=15*warner+4:=by nlinarith [congrArg (fun x:ℝ=>x*warner) w]
  unfold jx kt
  apply (div_eq_iff (pow_ne_zero _ w0_positive.ne')).mpr
  rw [warp_IR_eq]
  rw [t2,t3]
  -- reduce the degree-four polynomial using the defining quadratic.
  have h1:=congrArg (fun x:ℝ=>K warner^2*x) w
  have h2:=congrArg (fun x:ℝ=>K warner^2*warner*x) w
  have h3:=congrArg (fun x:ℝ=>K warner^2*warner^2*x) w
  have h4:=congrArg (fun x:ℝ=>K warner^2*warner^3*x) w
  nlinarith [h1,h2,h3,h4]

theorem normalized_trace_det (lam:ℝ):
    (lam • (1:Matrix (Fin 2) (Fin 2) ℝ)-normalizedJac).det=lam^2+lam-4:=by
  rw [Matrix.det_fin_two]
  have ht:jt*w0⁻¹= -1:=by simpa [div_eq_mul_inv] using jt_normalized
  have hc:jx*kt*w0⁻¹^2=4:=by
    have e:=cross_normalized
    rw [div_eq_mul_inv,mul_comm] at e
    simpa [mul_comm,mul_assoc,inv_pow] using e
  simp [normalizedJac,flowJac,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply]
  nlinarith [congrArg (fun x:ℝ=>lam*x) ht,hc]

def lampos:ℝ:=(-1+sqrt 17)/2
def lamneg:ℝ:=(-1-sqrt 17)/2

theorem characteristic_roots (lam:ℝ):
    (lam • (1:Matrix (Fin 2) (Fin 2) ℝ)-normalizedJac).det=0 ↔ lam=lampos ∨ lam=lamneg:=by
  rw [normalized_trace_det]
  have h:lam^2+lam-4=(lam-lampos)*(lam-lamneg):=by
    unfold lampos lamneg
    nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤17)]
  rw [h,mul_eq_zero,sub_eq_zero,sub_eq_zero]

theorem lam_signs :0<lampos ∧ lamneg<0:=by
  unfold lampos lamneg
  have s:=sq_sqrt (by norm_num : (0:ℝ)≤17)
  have n:=sqrt_nonneg (17:ℝ)
  constructor <;>nlinarith

#print axioms IR_flow_derivatives
#print axioms normalized_trace_det
#print axioms characteristic_roots
end AdS4CFT3.MABJM
