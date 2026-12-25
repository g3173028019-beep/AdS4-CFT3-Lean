import AdS4CFT3.MABJMMixedHessian
/-! Actual BPS vector field in the RG chamber. The sign structure
is determined by the exact critical-point polynomial, and the
superpotential increases along every real gradient-flow solution.
Existence of the global heteroclinic solution is a separate question. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Set Filter

def nullcline (t:ℝ):ℝ:= -2*t/(1-t)^2

theorem H_factor (t:ℝ):
    H t=K t*(t-1)*(t-warner)*(t+warner+4):=by
  unfold H
  nlinarith [congrArg (fun x:ℝ=>K t*x) warner_poly,
    congrArg (fun x:ℝ=>K t*t*x) warner_poly]

theorem F_factor (t X:ℝ):
    F t X=K t/(1-X)*(1-t)*(2*t+X*(1-t)^2):=by
  unfold F;ring

theorem nullcline_deriv {t:ℝ}(ht:t≠1):
    HasDerivAt nullcline (-2*(1+t)/(1-t)^3) t:=by
  unfold nullcline
  convert (((hasDerivAt_id' t).const_mul (-2)).fun_div (((hasDerivAt_id' t).const_sub 1).pow 2)
    (pow_ne_zero _ (sub_ne_zero.mpr ht.symm))) using 1
  simp only [Pi.pow_apply];field_simp [sub_ne_zero.mpr ht.symm];ring

theorem chamber_flow {t X:ℝ}(ht: t∈Ioo warner 0)(hX:X∈Ioo 0 (nullcline t)):
    0<flowT t X ∧ flowX t X<0:=by
  have t1: -1<t:=warner_range.1.trans ht.1
  have p:0<1-t^2:=by
    nlinarith [mul_pos (show 0<1+t by linarith) (show 0<1-t by linarith [ht.2])]
  have k:0<K t:=by unfold K;positivity
  have B:0<(1-t)^2:=sq_pos_of_pos (by linarith [ht.2])
  have N:0<nullcline t:=by unfold nullcline;exact div_pos (by linarith [ht.2]) B
  have U:nullcline t<1:=by
    unfold nullcline
    apply (div_lt_one B).mpr
    nlinarith [sq_nonneg t]
  have X1:X<1:=hX.2.trans U
  have f:F t X<0:=by
    rw [F_factor]
    have q:2*t+X*(1-t)^2<0:=by
      have h: X< -2*t/(1-t)^2:=hX.2
      have r: X*(1-t)^2< -2*t:=(lt_div_iff₀ B).mp h
      linarith
    exact mul_neg_of_pos_of_neg (mul_pos (div_pos k (sub_pos.mpr X1)) (by linarith [ht.2])) q
  have g:H t<0:=by
    rw [H_factor]
    have h1:t-1<0:=by linarith [ht.2]
    have h2:0<t-warner:=sub_pos.mpr ht.1
    have h3:0<t+warner+4:=by linarith [t1,warner_range.1]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg k h1) h2) h3
  unfold flowT flowX
  constructor
  · exact div_pos (mul_pos_of_neg_of_neg (neg_lt_zero.mpr p) f) (by norm_num)
  · exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) hX.1) g

theorem warp_gradient_identity {t X:ℝ}(ht:|t|<1)(hx:X∈Ioo 0 1):
    wt t X*flowT t X+wx t X*flowX t X=speed2 t X:=by
  have p:0<1-t^2:=by
    have h:=abs_lt.mp ht
    nlinarith [mul_pos (show 0<1+t by linarith [h.1]) (show 0<1-t by linarith [h.2])]
  unfold wt wx speed2 flowT flowX gt gx
  field_simp [p.ne',hx.1.ne',(sub_pos.mpr hx.2).ne'];ring

theorem W_along {T X:ℝ→ℝ}{r u v:ℝ}(ht:|T r|<1)(hx:X r≠1)
    (a:HasDerivAt T u r)(b:HasDerivAt X v r):
    HasDerivAt (fun r=>W (T r) (X r)) (wt (T r) (X r)*u+wx (T r) (X r)*v) r:=by
  have A:HasDerivAt (fun r=>K (T r)) (3*T r*K (T r)/(1-(T r)^2)*u) r:=(K_deriv ht).comp r a
  have B:HasDerivAt (fun r=>1-X r) (-v) r:=b.const_sub 1
  have C:HasDerivAt (fun r=>2*((T r)^3-1)+(X r)*(1-T r)^3)
    (6*(T r)^2*u+v*(1-T r)^3-3*(X r)*(1-T r)^2*u) r:=by
    convert (((a.pow 3).sub_const 1).const_mul 2).fun_add (b.fun_mul ((a.const_sub 1).pow 3)) using 1
    simp only [Pi.pow_apply];ring
  unfold W wt wx F H
  convert (A.fun_div B (sub_ne_zero.mpr hx.symm)).fun_mul C using 1
  have p:0<1-(T r)^2:=by
    have h:=abs_lt.mp ht
    nlinarith [mul_pos (show 0<1+T r by linarith [h.1]) (show 0<1-T r by linarith [h.2])]
  field_simp [p.ne',sub_ne_zero.mpr hx.symm];ring

theorem physical_flow_increases_W {T X:ℝ→ℝ}{r:ℝ}(ht:|T r|<1)(hx:X r∈Ioo 0 1)
    (a:HasDerivAt T (flowT (T r) (X r)) r)(b:HasDerivAt X (flowX (T r) (X r)) r):
    HasDerivAt (fun r=>W (T r) (X r)) (speed2 (T r) (X r)) r:=by
  apply (W_along ht hx.2.ne a b).congr_deriv
  exact warp_gradient_identity ht hx

#print axioms nullcline_deriv
#print axioms chamber_flow
#print axioms physical_flow_increases_W
end AdS4CFT3.MABJM
