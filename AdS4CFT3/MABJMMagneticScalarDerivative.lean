import AdS4CFT3.MABJMMagneticPotential
/-! Direct second-order constant-scalar equations, before imposing
BPS constraints. Differentiate the original physical scalar
potential and the flux energy at fixed horizon area and charges.
This supplements the supersymmetry equations with an independent
stationarity calculation, avoiding a hidden use of EOM integrability. -/
noncomputable section
namespace AdS4CFT3.MABJM.Magnetic
open Real Set

def magD1 (x y z X:ℝ):ℝ:=(2*X-1)*x*y*z-x
def magD2 (x y z X:ℝ):ℝ:=(2*X-1)*x*y*z+x
def magDxNum (x y z X:ℝ):ℝ:=
  2*magFN x y z X*magD1 x y z X+2*magFN y z x X*magD2 x y z X+
  2*magFN z x y X*magD2 x y z X+8*X*magHN x y z*(x*y*z-x)-6*magWN x y z X*magD1 x y z X

def magDXNum (x y z X:ℝ):ℝ:=
  4*x*y*z*(magFN x y z X+magFN y z x X+magFN z x y X)+
    4*magHN x y z^2-12*x*y*z*magWN x y z X

theorem scaled_num (x y z X:ℝ):
    HasDerivAt (fun s=>magPN (x*(1+s)) y z X) (magDxNum x y z X) 0:=by
  have D:HasDerivAt (fun s=>x*(1+s)) x 0:=by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_add 1).const_mul x
  have P:=((D.mul_const y).mul_const z)
  have f1:HasDerivAt (fun s=>magFN (x*(1+s)) y z X) (magD1 x y z X) 0:=by
    unfold magFN magD1
    convert ((P.const_mul (2*X-1)).fun_add ((D.add_const y).add_const z)).fun_sub (D.const_mul 2) using 1 <;> first | (funext s;ring) | ring
  have f2:HasDerivAt (fun s=>magFN y z (x*(1+s)) X) (magD2 x y z X) 0:=by
    unfold magFN magD2
    convert (((P.const_mul (2*X-1)).fun_add ((D.const_add (y+z)))).sub_const (2*y)) using 1 <;> first | (funext s;ring) | ring
  have f3:HasDerivAt (fun s=>magFN z (x*(1+s)) y X) (magD2 x y z X) 0:=by
    unfold magFN magD2
    convert (((P.const_mul (2*X-1)).fun_add ((D.const_add (y+z)))).sub_const (2*z)) using 1 <;> first | (funext s;ring) | ring
  have hh:HasDerivAt (fun s=>magHN (x*(1+s)) y z) (x*y*z-x) 0:=by
    unfold magHN
    convert P.fun_sub ((D.add_const y).add_const z) using 1 <;> first | (funext s;ring) | ring
  have ww:HasDerivAt (fun s=>magWN (x*(1+s)) y z X) (magD1 x y z X) 0:=by
    unfold magWN magD1
    convert (P.const_mul (2*X-1)).fun_sub ((D.add_const y).add_const z) using 1 <;> first | (funext s;ring) | ring
  unfold magPN magDxNum
  convert (((((f1.pow 2).fun_add (f2.pow 2)).fun_add (f3.pow 2)).fun_add ((hh.pow 2).const_mul (4*X))).fun_sub ((ww.pow 2).const_mul 3)) using 1
  simp
  ring

theorem scaled_den (x y z X:ℝ):
    HasDerivAt (fun s=>magPD (x*(1+s)) y z X) (magPD x y z X) 0:=by
  unfold magPD
  convert (((hasDerivAt_id' (0:ℝ)).const_add 1).const_mul (8*x*y*z*(1-X)^2)) using 1
  all_goals first | (funext s;ring) | ring

theorem scaled_potential {x y z X:ℝ}(hx:0<x)(hy:0<y)(hz:0<z)(hX:X≠1):
    HasDerivAt (fun s=>magPotential (x*(1+s)) y z X)
      ((magDxNum x y z X-magPN x y z X)/magPD x y z X) 0:=by
  have d:magPD x y z X≠0:=by
    unfold magPD
    exact mul_ne_zero (by positivity) (pow_ne_zero _ (sub_ne_zero.mpr hX.symm))
  unfold magPotential
  convert (scaled_num x y z X).fun_div (scaled_den x y z X) (by simpa using d) using 1
  simp
  field_simp [d]

theorem hyper_num (x y z X:ℝ):
    HasDerivAt (magPN x y z) (magDXNum x y z X) X:=by
  have P (i j k:ℝ):HasDerivAt (fun t=>magFN i j k t) (2*i*j*k) X:=by
    unfold magFN
    convert ((((((hasDerivAt_id' X).const_mul 2).sub_const 1).mul_const i).mul_const j).mul_const k).add_const (i+j+k-2*i) using 1 <;> first | (funext t;ring) | ring
  have W:HasDerivAt (magWN x y z) (2*x*y*z) X:=by
    unfold magWN
    convert ((((((hasDerivAt_id' X).const_mul 2).sub_const 1).mul_const x).mul_const y).mul_const z).sub_const (x+y+z) using 1 <;>ring
  unfold magPN magDXNum
  convert (((((P x y z).pow 2).fun_add ((P y z x).pow 2)).fun_add ((P z x y).pow 2)).fun_add
    (((hasDerivAt_id' X).const_mul 4).mul_const (magHN x y z^2))).fun_sub ((W.pow 2).const_mul 3) using 1
  ring

theorem hyper_potential {x y z X:ℝ}(hx:0<x)(hy:0<y)(hz:0<z)(hX:X≠1):
    HasDerivAt (magPotential x y z)
      ((magDXNum x y z X+2*magPN x y z X/(1-X))/magPD x y z X) X:=by
  have d:magPD x y z X≠0:=by
    unfold magPD
    exact mul_ne_zero (by positivity) (pow_ne_zero _ (sub_ne_zero.mpr hX.symm))
  have ff:HasDerivAt (magPD x y z) (-16*x*y*z*(1-X)) X:=by
    unfold magPD
    convert (((hasDerivAt_id' X).const_sub 1).pow 2).const_mul (8*x*y*z) using 1 <;>ring
  unfold magPotential
  convert (hyper_num x y z X).fun_div ff d using 1
  unfold magPD at d ⊢
  field_simp [hx.ne',hy.ne',hz.ne',sub_ne_zero.mpr hX.symm]
  ring

def offshellMagneticNorm (x y z m0 m1 m2 m3:ℝ):ℝ:=
  m0^2/(x*y*z)+y*z/x*m1^2+x*z/y*m2^2+x*y/z*m3^2

def scaledFluxDerivative (x y z m0 m1 m2 m3:ℝ):ℝ:=
  -m0^2/(x*y*z)-y*z/x*m1^2+x*z/y*m2^2+x*y/z*m3^2

theorem scaled_magnetic_derivative {x y z:ℝ}(hx:0<x)(hy:0<y)(hz:0<z)(m0 m1 m2 m3:ℝ):
    HasDerivAt (fun s=>offshellMagneticNorm (x*(1+s)) y z m0 m1 m2 m3)
      (scaledFluxDerivative x y z m0 m1 m2 m3) 0:=by
  have D:HasDerivAt (fun s=>x*(1+s)) x 0:=by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_add 1).const_mul x
  have A:HasDerivAt (fun s=>m0^2/(x*(1+s)*y*z)) (-m0^2/(x*y*z)) 0:=by
    convert (hasDerivAt_const (0:ℝ) (m0^2)).fun_div ((D.mul_const y).mul_const z)
      (by simpa using (show x*y*z≠0 by positivity)) using 1
    simp
    field_simp [hx.ne',hy.ne',hz.ne']
  have B:HasDerivAt (fun s=>y*z/(x*(1+s))*m1^2) (-y*z/x*m1^2) 0:=by
    convert ((hasDerivAt_const (0:ℝ) (y*z)).fun_div D (by simpa using hx.ne')).mul_const (m1^2) using 1
    simp
    field_simp [hx.ne'] <;> simp
  have C:HasDerivAt (fun s=>x*(1+s)*z/y*m2^2) (x*z/y*m2^2) 0:=
    (((D.mul_const z).div_const y).mul_const (m2^2))
  have E:HasDerivAt (fun s=>x*(1+s)*y/z*m3^2) (x*y/z*m3^2) 0:=
    (((D.mul_const y).div_const z).mul_const (m3^2))
  unfold offshellMagneticNorm scaledFluxDerivative
  convert ((A.fun_add B).fun_add C).fun_add E using 1 <;>ring

#print axioms scaled_potential
#print axioms hyper_potential
#print axioms scaled_magnetic_derivative
end AdS4CFT3.MABJM.Magnetic
