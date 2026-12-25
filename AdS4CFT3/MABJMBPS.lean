import AdS4CFT3.MABJMCritical
/-! Real symmetric flat-wall BPS system in dimensionless radial units.
The real slice sigma metric is G_tt=6/(1−t²)² and
G_XX=1/[2X(1−X)²], from the actual kinetic terms (X=|z|²).
The scalar BPS vector field is the gradient of W in that metric,
and the warp slope is -W/2. The supergravity potential relation
is verified, not assumed for two independent flows. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Set
def flowT (t X:ℝ):ℝ:= -(1-t^2)*F t X/2
def flowX (t X:ℝ):ℝ:=2*X*H t
def warpSlope (t X:ℝ):ℝ:= -W t X/2
def gt (t:ℝ):ℝ:=6/(1-t^2)^2
def gx (X:ℝ):ℝ:=1/(2*X*(1-X)^2)
def speed2 (t X:ℝ):ℝ:=gt t*flowT t X^2+gx X*flowX t X^2

theorem BPS_gradient {t X:ℝ}(ht:|t|<1)(hx:X∈Ioo 0 1):
    flowT t X=deriv (fun y=>W y X) t/gt t ∧
      flowX t X=deriv (W t) X/gx X:=by
  have p:0<1-t^2:=by
    have h:=abs_lt.mp ht
    nlinarith [mul_pos (show 0<1+t by linarith [h.1]) (show 0<1-t by linarith [h.2])]
  have h1:1-X≠0:=(sub_pos.mpr hx.2).ne'
  rw [(W_t_deriv ht hx.2.ne).deriv,(W_X_deriv hx.2.ne).deriv]
  unfold flowT flowX gt gx
  constructor <;> field_simp [p.ne',h1,hx.1.ne'] <;>ring

theorem BPS_constraint {t X:ℝ}(ht:|t|<1)(hx:X∈Ioo 0 1):
    3*warpSlope t X^2=speed2 t X/2-potential t X/2:=by
  have p:0<1-t^2:=by
    have h:=abs_lt.mp ht
    nlinarith [mul_pos (show 0<1+t by linarith [h.1]) (show 0<1-t by linarith [h.2])]
  have h1:1-X≠0:=(sub_pos.mpr hx.2).ne'
  unfold warpSlope speed2 gt gx flowT flowX potential
  field_simp [p.ne',h1,hx.1.ne'];ring

theorem BPS_IR_equilibrium:flowT warner (1/3)=0 ∧ flowX warner (1/3)=0:=by
  unfold flowT flowX
  rw [superpotential_zero_factors.1,superpotential_zero_factors.2]
  simp

theorem BPS_UV_equilibrium:flowT 0 0=0 ∧ flowX 0 0=0:=by
  norm_num [flowT,flowX,F,H,K]

theorem F_t_IR_derivative:
    HasDerivAt (fun t=>F t (1/3)) (3*K warner*(1+warner)) warner:=by
  have P:HasDerivAt (fun t:ℝ=>2*(t-t^2)+(1/3)*(1-t)^3)
      (2-4*warner- (1-warner)^2) warner:=by
    convert ((((hasDerivAt_id' warner).fun_sub ((hasDerivAt_id' warner).pow 2)).const_mul 2).fun_add
      ((((hasDerivAt_id' warner).const_sub 1).pow 3).const_mul (1/3))) using 1 <;>ring
  have h0:2*(warner-warner^2)+(1/3:ℝ)*(1-warner)^3=0:=by
    have t:=warner_poly
    have t1:=congrArg (fun x:ℝ=>x*warner) t
    nlinarith
  have D:=((K_deriv warner_abs).div_const (1-(1/3:ℝ))).fun_mul P
  rw [h0,mul_zero,zero_add] at D
  unfold F
  apply D.congr_deriv
  norm_num
  nlinarith [congrArg (fun x:ℝ=>K warner*x) warner_poly]

theorem F_X_IR_derivative:
    HasDerivAt (F warner) (3/2*K warner*(1-warner)^3) (1/3):=by
  have P:HasDerivAt (fun X:ℝ=>2*(warner-warner^2)+X*(1-warner)^3) ((1-warner)^3) (1/3):=by
    convert ((hasDerivAt_id' (1/3:ℝ)).mul_const ((1-warner)^3)).const_add (2*(warner-warner^2)) using 1 <;>ring
  have D:=((hasDerivAt_const (1/3:ℝ) (K warner)).fun_div ((hasDerivAt_id' (1/3:ℝ)).const_sub 1) (by norm_num)).fun_mul P
  have h0:2*(warner-warner^2)+(1/3:ℝ)*(1-warner)^3=0:=by
    have t:=warner_poly
    have t1:=congrArg (fun x:ℝ=>x*warner) t
    nlinarith
  rw [h0,mul_zero,zero_add] at D
  unfold F
  convert D using 1 <;>norm_num <;>ring <;>trivial

theorem H_t_IR_derivative:
    HasDerivAt H (-6*K warner*(1+warner)) warner:=by
  have P:HasDerivAt (fun t:ℝ=>2*(t^3-1)+(1-t)^3) (6*warner^2-3*(1-warner)^2) warner:=by
    convert ((((hasDerivAt_id' warner).pow 3).sub_const 1).const_mul 2).fun_add
      (((hasDerivAt_id' warner).const_sub 1).pow 3) using 1 <;>ring
  have h0:2*(warner^3-1)+(1-warner)^3=0:=by
    have t:=warner_poly
    have t1:=congrArg (fun x:ℝ=>x*warner) t
    nlinarith
  have D:=(K_deriv warner_abs).fun_mul P
  rw [h0,mul_zero,zero_add] at D
  unfold H
  apply D.congr_deriv
  nlinarith [congrArg (fun x:ℝ=>K warner*x) warner_poly]

#print axioms BPS_gradient
#print axioms BPS_constraint
#print axioms F_t_IR_derivative
#print axioms H_t_IR_derivative
end AdS4CFT3.MABJM
