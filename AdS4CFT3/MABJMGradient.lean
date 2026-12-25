import AdS4CFT3.MABJMUVSpectrum
/-! Explicit physical gradient of the real-slice gauged-supergravity
potential. This is used to check the IR mass matrix independently of
just reading off supersymmetric linear flow exponents. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Set
def ft (t X:ℝ):ℝ:=3*t*F t X/(1-t^2)+K t/(1-X)*(2-4*t-3*X*(1-t)^2)
def fx (t X:ℝ):ℝ:=K t/(1-X)^2*(2*(t-t^2)+(1-t)^3)
def htD (t:ℝ):ℝ:=3*t*H t/(1-t^2)+K t*(6*t^2-3*(1-t)^2)
def wt (t X:ℝ):ℝ:= -3*F t X/(1-t^2)
def wx (t X:ℝ):ℝ:= H t/(1-X)^2
def potT (t X:ℝ):ℝ:=3*F t X*ft t X+4*X/(1-X)^2*H t*htD t-3*W t X*wt t X
def potX (t X:ℝ):ℝ:=3*F t X*fx t X+2*(1+X)/(1-X)^3*H t^2-3*W t X*wx t X

theorem f_t {t X:ℝ}(ht:|t|<1)(hx:X≠1):
    HasDerivAt (fun y=>F y X) (ft t X) t:=by
  have A:HasDerivAt (fun y:ℝ=>2*(y-y^2)+X*(1-y)^3) (2-4*t-3*X*(1-t)^2) t:=by
    convert ((((hasDerivAt_id' t).fun_sub ((hasDerivAt_id' t).pow 2)).const_mul 2).fun_add
      ((((hasDerivAt_id' t).const_sub 1).pow 3).const_mul X)) using 1 <;>ring
  have D:=((K_deriv ht).div_const (1-X)).fun_mul A
  unfold ft F
  convert D using 1
  ring

theorem f_X {t X:ℝ}(hx:X≠1):HasDerivAt (F t) (fx t X) X:=by
  have A:HasDerivAt (fun y:ℝ=>2*(t-t^2)+y*(1-t)^3) ((1-t)^3) X:=by
    convert ((hasDerivAt_id' X).mul_const ((1-t)^3)).const_add (2*(t-t^2)) using 1 <;>ring
  have D:=((hasDerivAt_const X (K t)).fun_div ((hasDerivAt_id' X).const_sub 1) (sub_ne_zero.mpr hx.symm)).fun_mul A
  unfold F fx
  convert D using 1
  field_simp [sub_ne_zero.mpr hx.symm];ring

theorem h_t {t:ℝ}(ht:|t|<1):HasDerivAt H (htD t) t:=by
  have A:HasDerivAt (fun y:ℝ=>2*(y^3-1)+(1-y)^3) (6*t^2-3*(1-t)^2) t:=by
    convert ((((hasDerivAt_id' t).pow 3).sub_const 1).const_mul 2).fun_add
      (((hasDerivAt_id' t).const_sub 1).pow 3) using 1 <;>ring
  unfold H htD
  convert (K_deriv ht).fun_mul A using 1
  unfold H;ring

theorem pot_t_deriv {t X:ℝ}(ht:|t|<1)(hx:X≠1):
    HasDerivAt (fun y=>potential y X) (potT t X) t:=by
  have A:=((f_t ht hx).pow 2).const_mul 3
  have B:=((h_t ht).pow 2).const_mul (4*X/(1-X)^2)
  have C:=((W_t_deriv ht hx).pow 2).const_mul 3
  unfold potential potT wt
  convert ((A.fun_add B).fun_sub C).div_const 2 using 1
  ring

theorem pot_X_deriv {t X:ℝ}(hx:X≠1):
    HasDerivAt (potential t) (potX t X) X:=by
  have A:=((f_X hx (t:=t)).pow 2).const_mul 3
  have C:=((W_X_deriv hx (t:=t)).pow 2).const_mul 3
  have B:HasDerivAt (fun X:ℝ=>4*X/(1-X)^2) (4*(1+X)/(1-X)^3) X:=by
    convert (((hasDerivAt_id' X).const_mul 4).fun_div (((hasDerivAt_id' X).const_sub 1).pow 2) (pow_ne_zero _ (sub_ne_zero.mpr hx.symm))) using 1
    simp only [Pi.pow_apply];field_simp [sub_ne_zero.mpr hx.symm];ring
  unfold potential potX wx
  convert ((A.fun_add (B.mul_const (H t^2))).fun_sub C).div_const 2 using 1
  ring

theorem ft_IR:ft warner (1/3)=3*K warner*(1+warner):=
  (f_t warner_abs (by norm_num : (1/3:ℝ)≠1)).unique F_t_IR_derivative
theorem fx_IR:fx warner (1/3)=3/2*K warner*(1-warner)^3:=
  (f_X (t:=warner) (by norm_num : (1/3:ℝ)≠1)).unique F_X_IR_derivative
theorem ht_IR:htD warner= -6*K warner*(1+warner):=
  (h_t warner_abs).unique H_t_IR_derivative

#print axioms pot_t_deriv
#print axioms pot_X_deriv
end AdS4CFT3.MABJM
