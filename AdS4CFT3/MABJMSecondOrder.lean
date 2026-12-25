import AdS4CFT3.MABJMFlowGravity
/-! Actual second-order sigma-model scalar equations reduce to the
BPS vector field and its directional acceleration. The connection
terms are from the real diagonal kinetic metric, not flat scalars.
Acceleration is written as the partial Jacobian acting on the BPS
velocity; a regular solution of the first-order flow has this
acceleration by the chain rule. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Set
def accelT (t X:ℝ):ℝ:=(t*F t X-(1-t^2)/2*ft t X)*flowT t X-(1-t^2)/2*fx t X*flowX t X
def accelX (t X:ℝ):ℝ:=2*X*htD t*flowT t X+2*H t*flowX t X

theorem mixed_W_relation {t X:ℝ}(ht:|t|<1)(hx:X∈Ioo 0 1):
    3*(1-X)^2*fx t X+(1-t^2)*htD t=0:=by
  have h:=abs_lt.mp ht
  have p:0<1-t^2:=by nlinarith [mul_pos (show 0<1+t by linarith [h.1]) (show 0<1-t by linarith [h.2])]
  unfold fx htD H
  field_simp [p.ne',(sub_pos.mpr hx.2).ne'];ring

theorem second_order_scalar_equations {t X:ℝ}(ht:|t|<1)(hx:X∈Ioo 0 1):
    accelT t X+3*warpSlope t X*flowT t X+2*t/(1-t^2)*flowT t X^2=potT t X/(2*gt t) ∧
    accelX t X+3*warpSlope t X*flowX t X+(-1/(2*X)+1/(1-X))*flowX t X^2=potX t X/(2*gx X):=by
  have h:=abs_lt.mp ht
  have p:0<1-t^2:=by nlinarith [mul_pos (show 0<1+t by linarith [h.1]) (show 0<1-t by linarith [h.2])]
  have rel:=mixed_W_relation ht hx
  have E:fx t X= -(1-t^2)*htD t/(3*(1-X)^2):=by
    apply (eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_pos.mpr hx.2).ne'))).mpr
    linarith
  unfold accelT accelX warpSlope flowT flowX potT potX wt wx gt gx
  rw [E]
  constructor <;> field_simp [p.ne',hx.1.ne',(sub_pos.mpr hx.2).ne'] <;>ring

#print axioms second_order_scalar_equations
end AdS4CFT3.MABJM
