import AdS4CFT3.MABJMMagneticGeometry
/-! Actual magnetic BPS superpotentials, arXiv:1801.03135
eqs. (5.5),(5.8); X=tanh²χ and xi=e^(2λi).
Differentiate before imposing the cubic constraint. These are
the derivatives that enter the scalar equations (5.7), not
derivatives of a restricted on-shell value. -/
noncomputable section
namespace AdS4CFT3.MABJM.Magnetic
open Real Set

def wMag (x y z X:ℝ):ℝ:=
  ((2*X-1)*x*y*z-(x+y+z))/(2*sqrt (x*y*z)*(1-X))

def hMag (x y z m0 m1 m2 m3:ℝ):ℝ:=
  (m0+m1*y*z+m2*x*z+m3*x*y)/(2*sqrt (2*x*y*z))

def wLam (x y z X:ℝ):ℝ:=
  ((2*X-1)*x*y*z+(x+y+z)-2*x)/(2*sqrt (x*y*z)*(1-X))

def hLam (x y z m0 m1 m2 m3:ℝ):ℝ:=
  (m2*x*z+m3*x*y-m0-m1*y*z)/(2*sqrt (2*x*y*z))

theorem w_x_derivative {x y z X:ℝ}(hx:0<x)(hy:0<y)(hz:0<z)(hX:X≠1):
    HasDerivAt (fun s=>wMag s y z X) (wLam x y z X/(2*x)) x:=by
  have p:0<x*y*z:=by positivity
  have P:=((hasDerivAt_id' x).mul_const y).mul_const z
  have S:HasDerivAt (fun s=>s+y+z) 1 x:=((hasDerivAt_id' x).add_const y).add_const z
  have A:HasDerivAt (fun s=>(2*X-1)*s*y*z-(s+y+z)) ((2*X-1)*y*z-1) x:=by
    convert (P.const_mul (2*X-1)).fun_sub S using 1 <;> first | (funext t; ring) | ring
  have B:=((P.sqrt p.ne').const_mul 2).mul_const (1-X)
  have D:2*sqrt (x*y*z)*(1-X)≠0:=mul_ne_zero (by positivity) (sub_ne_zero.mpr hX.symm)
  unfold wMag wLam
  convert A.fun_div B D using 1
  field_simp [hx.ne',hy.ne',hz.ne',(sqrt_pos.mpr p).ne',sub_ne_zero.mpr hX.symm]
  rw [sq_sqrt p.le]
  ring

theorem h_x_derivative {x y z m0 m1 m2 m3:ℝ}(hx:0<x)(hy:0<y)(hz:0<z):
    HasDerivAt (fun s=>hMag s y z m0 m1 m2 m3) (hLam x y z m0 m1 m2 m3/(2*x)) x:=by
  have p:0<2*x*y*z:=by positivity
  have P:=(((hasDerivAt_id' x).const_mul 2).mul_const y).mul_const z
  have A:HasDerivAt (fun s=>m0+m1*y*z+m2*s*z+m3*s*y) (m2*z+m3*y) x:=by
    convert ((((hasDerivAt_id' x).const_mul m2).mul_const z).const_add (m0+m1*y*z)).fun_add
      (((hasDerivAt_id' x).const_mul m3).mul_const y) using 1 <;>ring
  have B:HasDerivAt (fun s=>2*sqrt (2*s*y*z)) (2*(2*1*y*z/(2*sqrt (2*x*y*z)))) x:=(P.sqrt p.ne').const_mul 2
  unfold hMag hLam
  convert A.fun_div B (by positivity : 2*sqrt (2*x*y*z)≠0) using 1
  field_simp [hx.ne',hy.ne',hz.ne',(sqrt_pos.mpr p).ne']
  rw [show x*z*y*2=2*x*y*z by ring,sq_sqrt p.le]
  ring

theorem w_hyper_derivative {x y z X:ℝ}(hx:0<x)(hy:0<y)(hz:0<z)(hX:X≠1):
    HasDerivAt (wMag x y z) ((x*y*z-(x+y+z))/(2*sqrt (x*y*z)*(1-X)^2)) X:=by
  have p:0<x*y*z:=by positivity
  have A:HasDerivAt (fun s=>(2*s-1)*x*y*z-(x+y+z)) (2*x*y*z) X:=by
    convert ((((((hasDerivAt_id' X).const_mul 2).sub_const 1).mul_const x).mul_const y).mul_const z).sub_const (x+y+z) using 1 <;>ring
  have B:HasDerivAt (fun s=>2*sqrt (x*y*z)*(1-s)) (-2*sqrt (x*y*z)) X:=by
    convert ((hasDerivAt_id' X).const_sub 1).const_mul (2*sqrt (x*y*z)) using 1 <;>ring
  unfold wMag
  convert A.fun_div B (mul_ne_zero (by positivity) (sub_ne_zero.mpr hX.symm)) using 1
  field_simp [(sqrt_pos.mpr p).ne',sub_ne_zero.mpr hX.symm]
  ring

theorem w_cycle (x y z X:ℝ):wMag x y z X=wMag y z x X:=by
  unfold wMag
  have e:x*y*z=y*z*x:=by ring
  rw [e]
  ring

theorem h_cycle (x y z m0 m1 m2 m3:ℝ):hMag x y z m0 m1 m2 m3=hMag y z x m0 m2 m3 m1:=by
  unfold hMag
  have e:2*x*y*z=2*y*z*x:=by ring
  rw [e]
  ring

#print axioms w_x_derivative
#print axioms h_x_derivative
#print axioms w_hyper_derivative
end AdS4CFT3.MABJM.Magnetic
