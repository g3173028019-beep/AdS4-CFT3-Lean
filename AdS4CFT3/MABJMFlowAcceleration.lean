import AdS4CFT3.MABJMSecondOrder
noncomputable section
namespace AdS4CFT3.MABJM
open Real Set

theorem F_along {T X:ℝ→ℝ}{r u v:ℝ}(ht:|T r|<1)(hx:X r≠1)
    (a:HasDerivAt T u r)(b:HasDerivAt X v r):
    HasDerivAt (fun r=>F (T r) (X r)) (ft (T r) (X r)*u+fx (T r) (X r)*v) r:=by
  have A:HasDerivAt (fun r=>K (T r)) (3*T r*K (T r)/(1-(T r)^2)*u) r:=(K_deriv ht).comp r a
  have B:HasDerivAt (fun r=>1-X r) (-v) r:=b.const_sub 1
  have C:HasDerivAt (fun r=>2*(T r-(T r)^2)+(X r)*(1-T r)^3)
    ((2-4*T r-3*X r*(1-T r)^2)*u+v*(1-T r)^3) r:=by
    convert ((a.fun_sub (a.pow 2)).const_mul 2).fun_add (b.fun_mul ((a.const_sub 1).pow 3)) using 1
    simp only [Pi.pow_apply,Pi.neg_apply];ring
  unfold F ft fx
  convert (A.fun_div B (sub_ne_zero.mpr hx.symm)).fun_mul C using 1
  have p:0<1-(T r)^2:=by
    have h:=abs_lt.mp ht;nlinarith [mul_pos (show 0<1+T r by linarith [h.1]) (show 0<1-T r by linarith [h.2])]
  unfold F;field_simp [p.ne',sub_ne_zero.mpr hx.symm];ring

theorem trajectory_acceleration {T X:ℝ→ℝ}{r:ℝ}(ht:|T r|<1)(hx:X r∈Ioo 0 1)
    (a:HasDerivAt T (flowT (T r) (X r)) r)(b:HasDerivAt X (flowX (T r) (X r)) r):
    HasDerivAt (fun r=>flowT (T r) (X r)) (accelT (T r) (X r)) r ∧
      HasDerivAt (fun r=>flowX (T r) (X r)) (accelX (T r) (X r)) r:=by
  have C:=@F_along T X r _ _ ht hx.2.ne a b
  have D:HasDerivAt (fun r=>H (T r)) (htD (T r)*flowT (T r) (X r)) r:=(h_t ht).comp r a
  constructor
  · unfold accelT flowT
    convert ((((a.pow 2).const_sub 1).neg).fun_mul C).div_const 2 using 1
    simp only [Pi.pow_apply,Pi.neg_apply];unfold flowT;ring
  · unfold accelX flowX
    convert (b.const_mul 2).fun_mul D using 1
    unfold flowX;ring

#print axioms F_along
#print axioms trajectory_acceleration
end AdS4CFT3.MABJM
