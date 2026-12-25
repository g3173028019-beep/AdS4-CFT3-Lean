import AdS4CFT3.MABJMMagneticMaxwell
/-! Independent identification of the magnetic superpotential
expression with the *original* complex-scalar potential on its
real slice, using xi=(1−ti)/(1+ti). This establishes the actual
potential used in the Einstein check, without treating the
gradient expression as an unrelated black-hole model. -/
noncomputable section
namespace AdS4CFT3.MABJM.Magnetic
open Real Set

def diskFromXi (x:ℝ):ℝ:=(1-x)/(1+x)
def xiQ (x y z:ℝ):ℝ:=(1+x)*(1+y)*(1+z)
def magWN (x y z X:ℝ):ℝ:=(2*X-1)*x*y*z-(x+y+z)
def magFN (x y z X:ℝ):ℝ:=(2*X-1)*x*y*z+(x+y+z)-2*x
def magHN (x y z:ℝ):ℝ:=x*y*z-(x+y+z)
def magPN (x y z X:ℝ):ℝ:=
  magFN x y z X^2+magFN y z x X^2+magFN z x y X^2+
    4*X*magHN x y z^2-3*magWN x y z X^2
def magPD (x y z X:ℝ):ℝ:=8*x*y*z*(1-X)^2
def magPotential (x y z X:ℝ):ℝ:=magPN x y z X/magPD x y z X

theorem one_disk_sq {x:ℝ}(hx:0<x):1-diskFromXi x^2=4*x/(1+x)^2:=by
  unfold diskFromXi
  field_simp [show 1+x≠0 by positivity]
  ring

theorem xi_real_potential {x y z X:ℝ}(hx:0<x)(hy:0<y)(hz:0<z)(hX:X≠1):
    triplePotential (diskFromXi x) (diskFromXi y) (diskFromXi z) X=magPotential x y z X:=by
  have p:0<1+x:=by positivity
  have q:0<1+y:=by positivity
  have r:0<1+z:=by positivity
  have e1:tripleF (diskFromXi x) (diskFromXi y) (diskFromXi z) X=4*magFN x y z X/xiQ x y z:=by
    unfold tripleF tripleP diskFromXi magFN xiQ
    field_simp [p.ne',q.ne',r.ne'];ring
  have e2:tripleF (diskFromXi y) (diskFromXi z) (diskFromXi x) X=4*magFN y z x X/xiQ x y z:=by
    unfold tripleF tripleP diskFromXi magFN xiQ
    field_simp [p.ne',q.ne',r.ne'];ring
  have e3:tripleF (diskFromXi z) (diskFromXi x) (diskFromXi y) X=4*magFN z x y X/xiQ x y z:=by
    unfold tripleF tripleP diskFromXi magFN xiQ
    field_simp [p.ne',q.ne',r.ne'];ring
  have ew:tripleW (diskFromXi x) (diskFromXi y) (diskFromXi z) X=4*magWN x y z X/xiQ x y z:=by
    unfold tripleW tripleP diskFromXi magWN xiQ
    field_simp [p.ne',q.ne',r.ne'];ring
  have eh:tripleH (diskFromXi x) (diskFromXi y) (diskFromXi z)=4*magHN x y z/xiQ x y z:=by
    unfold tripleH tripleP diskFromXi magHN xiQ
    field_simp [p.ne',q.ne',r.ne'];ring
  unfold triplePotential tripleNum tripleDen magPotential
  rw [e1,e2,e3,ew,eh,one_disk_sq hx,one_disk_sq hy,one_disk_sq hz]
  unfold magPN magPD xiQ
  field_simp [hx.ne',hy.ne',hz.ne',p.ne',q.ne',r.ne',sub_ne_zero.mpr hX.symm]
  ring

theorem mag_potential_gradient {x y z X:ℝ}(hx:0<x)(hy:0<y)(hz:0<z)(hX:X≠1):
    magPotential x y z X=
      ((wLam x y z X)^2+(wLam y z x X)^2+(wLam z x y X)^2+
      X*(x*y*z-(x+y+z))^2/(x*y*z*(1-X)^2)-3*(wMag x y z X)^2)/2:=by
  unfold magPotential magPN magPD magFN magWN magHN wLam wMag
  have p:0<x*y*z:=by positivity
  have s:0<sqrt (x*y*z):=sqrt_pos.mpr p
  have e2:sqrt (y*z*x)=sqrt (x*y*z):=by congr 1;ring
  have e3:sqrt (z*x*y)=sqrt (x*y*z):=by congr 1;ring
  rw [e2,e3]
  simp only [div_pow,mul_pow,sq_sqrt p.le]
  field_simp [hx.ne',hy.ne',hz.ne',sub_ne_zero.mpr hX.symm]
  ring

theorem original_attractor_potential {a b c:ℝ}(h:simplex a b c):
    triplePotential (diskFromXi (xi a b c)) (diskFromXi (xi b c a)) (diskFromXi (xi c a b)) (ps a b c)=horizonPotential a b c:=by
  have h2:simplex b c a:=⟨h.2.1,h.2.2.1,h.1,by linarith [h.2.2.2]⟩
  have h3:simplex c a b:=⟨h.2.2.1,h.1,h.2.1,by linarith [h.2.2.2]⟩
  have hX:ps a b c≠1:=(pair_le h).trans_lt (by norm_num) |>.ne
  rw [xi_real_potential (xi_pos h) (xi_pos h2) (xi_pos h3) hX,
    mag_potential_gradient (xi_pos h) (xi_pos h2) (xi_pos h3) hX]
  unfold horizonPotential bpsWLam bpsW
  have e2:ps b c a=ps a b c:=by unfold ps;ring
  have e3:ps c a b=ps a b c:=by unfold ps;ring
  rw [e2,e3,xi_cubic h,sub_self]
  simp
  -- numerator of the vanished hyper derivative is zero

#print axioms xi_real_potential
#print axioms original_attractor_potential
end AdS4CFT3.MABJM.Magnetic
