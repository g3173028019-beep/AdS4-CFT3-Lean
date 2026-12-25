import AdS4CFT3.MABJMFMatch
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! Actual first derivatives of the supergravity scalar functions.
The IR Warner point is stationary on the real SU(3)-symmetric scalar
slice, not merely a value of the potential inserted from a table. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Set

theorem K_deriv {t:ℝ}(ht:|t|<1):
    HasDerivAt K (3*t*K t/(1-t^2)) t:=by
  have p:0<1-t^2:=by
    have h:=abs_lt.mp ht
    nlinarith [mul_pos (show 0<1+t by linarith [h.1]) (show 0<1-t by linarith [h.2])]
  have h:HasDerivAt (fun x:ℝ=>1-x^2) (-2*t) t:=by
    convert ((hasDerivAt_id' t).pow 2).const_sub 1 using 1 <;>ring
  have D:=(h.sqrt p.ne').pow 3
  unfold K
  convert (hasDerivAt_const t (1:ℝ)).fun_div D (pow_ne_zero 3 (sqrt_pos.mpr p).ne') using 1
  simp only [Pi.pow_apply]
  set Q:=sqrt (1-t^2)
  have Qn:Q≠0:=(sqrt_pos.mpr p).ne'
  have sq:Q^2=1-t^2:=sq_sqrt p.le
  rw [←sq]
  field_simp [Qn];ring

theorem W_t_deriv {t X:ℝ}(ht:|t|<1)(hx:X≠1):
    HasDerivAt (fun y=>W y X) (-3*F t X/(1-t^2)) t:=by
  have p:0<1-t^2:=by
    have h:=abs_lt.mp ht
    nlinarith [mul_pos (show 0<1+t by linarith [h.1]) (show 0<1-t by linarith [h.2])]
  have A:HasDerivAt (fun y:ℝ=>2*(y^3-1)+X*(1-y)^3) (6*t^2-3*X*(1-t)^2) t:=by
    convert ((((hasDerivAt_id' t).pow 3).sub_const 1).const_mul 2).fun_add
      ((((hasDerivAt_id' t).const_sub 1).pow 3).const_mul X) using 1 <;>ring
  have D:=((K_deriv ht).div_const (1-X)).fun_mul A
  unfold W F
  convert D using 1
  field_simp [p.ne',sub_ne_zero.mpr hx.symm];ring

theorem W_X_deriv {t X:ℝ}(hx:X≠1):
    HasDerivAt (W t) (H t/(1-X)^2) X:=by
  have A:HasDerivAt (fun y:ℝ=>2*(t^3-1)+y*(1-t)^3) ((1-t)^3) X:=by
    convert ((hasDerivAt_id' X).mul_const ((1-t)^3)).const_add (2*(t^3-1)) using 1 <;>ring
  have D:=((hasDerivAt_const X (K t)).fun_div ((hasDerivAt_id' X).const_sub 1) (sub_ne_zero.mpr hx.symm)).fun_mul A
  unfold W H
  convert D using 1
  field_simp [sub_ne_zero.mpr hx.symm];ring

theorem warner_abs:|warner|<1:=by
  exact abs_lt.mpr ⟨warner_range.1,warner_range.2.trans (by norm_num)⟩

theorem IR_W_stationary:
    HasDerivAt (fun t=>W t (1/3)) 0 warner ∧ HasDerivAt (W warner) 0 (1/3):=by
  have t:=W_t_deriv (X:=1/3) warner_abs (by norm_num)
  have x:=W_X_deriv (t:=warner) (X:=1/3) (by norm_num)
  rw [superpotential_zero_factors.1,mul_zero,zero_div] at t
  rw [superpotential_zero_factors.2,zero_div] at x
  exact ⟨t,x⟩

theorem IR_potential_t_stationary:HasDerivAt (fun t=>potential t (1/3)) 0 warner:=by
  have p:0<1-warner^2:=by
    have h:=warner_range
    nlinarith [mul_pos (show 0<1+warner by linarith [h.1]) (show 0<1-warner by linarith [h.2])]
  have f:DifferentiableAt ℝ (fun t=>F t (1/3)) warner:=by
    unfold F K;fun_prop (disch:=first | exact p.ne' | exact pow_ne_zero 3 (sqrt_pos.mpr p).ne' | norm_num)
  have g:DifferentiableAt ℝ H warner:=by
    unfold H K;fun_prop (disch:=first | exact p.ne' | exact pow_ne_zero 3 (sqrt_pos.mpr p).ne')
  have A:=f.hasDerivAt.pow 2
  have B:=g.hasDerivAt.pow 2
  rw [superpotential_zero_factors.1] at A
  rw [superpotential_zero_factors.2] at B
  norm_num at A B
  have C:=IR_W_stationary.1.pow 2
  rw [mul_zero] at C
  unfold potential
  convert (((A.const_mul 3).fun_add (B.const_mul (4*(1/3)/(1-1/3)^2))).fun_sub (C.const_mul 3)).div_const 2 using 1 <;>norm_num

#print axioms W_t_deriv
#print axioms W_X_deriv
#print axioms IR_potential_t_stationary
end AdS4CFT3.MABJM
