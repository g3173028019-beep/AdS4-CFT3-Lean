import AdS4CFT3.MABJMCartanMass
/-! Verify that the unequal-real-scalar potential is genuinely the
special Kähler superpotential expression. Three independent
covariant scalar derivatives and the hypermultiplet derivative
produce the exact numerator, retaining all three distinct scalars.
Thus the preceding Cartan Hessian is not inferred by a guessed
off-diagonal extension of the singlet potential. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Set

def diskK (x:ℝ):ℝ:=1/sqrt (1-x^2)
def tripleK (x y z:ℝ):ℝ:=diskK x*diskK y*diskK z
def allW (x y z X:ℝ):ℝ:=tripleK x y z*tripleW x y z X/(1-X)
def allF (x y z X:ℝ):ℝ:=tripleK x y z*tripleF x y z X/(1-X)
def allH (x y z:ℝ):ℝ:=tripleK x y z*tripleH x y z

theorem disk_pos {x:ℝ}(hx:|x|<1):0<1-x^2:=by
  have h:=abs_lt.mp hx
  nlinarith [mul_pos (show 0<1+x by linarith [h.1]) (show 0<1-x by linarith [h.2])]

theorem diskK_deriv {x:ℝ}(hx:|x|<1):
    HasDerivAt diskK (x*diskK x/(1-x^2)) x:=by
  have p:=disk_pos hx
  have A:=((hasDerivAt_id' x).pow 2).const_sub 1
  have B:=A.sqrt p.ne'
  unfold diskK
  have C:HasDerivAt (fun t=>1/sqrt (1-t^2))
    (-(1*(-(2*x^(2-1)*1)/(2*sqrt (1-x^2))))/(sqrt (1-x^2))^2) x:=by
    convert (hasDerivAt_const x (1:ℝ)).fun_div B (sqrt_pos.mpr p).ne' using 1
    simp
  convert C using 1
  rw [sq_sqrt p.le]
  field_simp [p.ne',(sqrt_pos.mpr p).ne']
  ring

theorem allW_x {x y z X:ℝ}(hx:|x|<1)(hX:X≠1):
    HasDerivAt (fun t=>allW t y z X) (-allF x y z X/(1-x^2)) x:=by
  have A:HasDerivAt (fun t=>tripleK t y z) (x*tripleK x y z/(1-x^2)) x:=by
    unfold tripleK
    convert (((diskK_deriv hx).mul_const (diskK y)).mul_const (diskK z)) using 1
    ring
  have B:HasDerivAt (fun t=>tripleW t y z X) (2*y*z-X*(1-y)*(1-z)) x:=by
    unfold tripleW tripleP
    convert (((((hasDerivAt_id' x).mul_const y).mul_const z).sub_const 1).const_mul 2).fun_add
      ((((hasDerivAt_id' x).const_sub 1).mul_const (1-y)).mul_const ((1-z)*X)) using 1 <;> first | (funext t; ring) | ring
  unfold allW allF
  convert (A.fun_mul B).div_const (1-X) using 1
  unfold tripleW tripleF tripleP
  field_simp [(disk_pos hx).ne',sub_ne_zero.mpr hX.symm]
  ring

theorem allW_cycle (x y z X:ℝ):
    allW x y z X=allW y z x X:=by unfold allW tripleK tripleW tripleP;ring

theorem allW_y {x y z X:ℝ}(hy:|y|<1)(hX:X≠1):
    HasDerivAt (fun t=>allW x t z X) (-allF y z x X/(1-y^2)) y:=by
  simp_rw [allW_cycle x]
  exact allW_x hy hX

theorem allW_z {x y z X:ℝ}(hz:|z|<1)(hX:X≠1):
    HasDerivAt (fun t=>allW x y t X) (-allF z x y X/(1-z^2)) z:=by
  simp_rw [allW_cycle x,allW_cycle y]
  exact allW_x hz hX

theorem allW_X {x y z X:ℝ}(hX:X≠1):
    HasDerivAt (allW x y z) (allH x y z/(1-X)^2) X:=by
  have A:HasDerivAt (fun t=>tripleK x y z*tripleW x y z t)
      (tripleK x y z*tripleP x y z) X:=by
    unfold tripleW
    convert (((hasDerivAt_id' X).mul_const (tripleP x y z)).const_add (2*(x*y*z-1))).const_mul (tripleK x y z) using 1 <;>ring
  unfold allW allH
  convert A.fun_div ((hasDerivAt_id' X).const_sub 1) (sub_ne_zero.mpr hX.symm) using 1
  field_simp [sub_ne_zero.mpr hX.symm]
  unfold tripleW tripleH
  ring

theorem tripleK_square {x y z:ℝ}(hx:|x|<1)(hy:|y|<1)(hz:|z|<1):
    tripleK x y z^2=1/((1-x^2)*(1-y^2)*(1-z^2)):=by
  unfold tripleK diskK
  simp only [mul_pow,div_pow,one_pow,sq_sqrt (disk_pos hx).le,sq_sqrt (disk_pos hy).le,sq_sqrt (disk_pos hz).le]
  rw [one_div,one_div,one_div,one_div,mul_inv_rev,mul_inv_rev]
  ring

theorem physical_triple_potential {x y z X:ℝ}(hx:|x|<1)(hy:|y|<1)(hz:|z|<1)(hX:X≠1):
    triplePotential x y z X=
    (allF x y z X^2+allF y z x X^2+allF z x y X^2+
      4*X/(1-X)^2*allH x y z^2-3*allW x y z X^2)/2:=by
  unfold triplePotential tripleNum tripleDen allF allH allW
  simp only [mul_pow,div_pow, tripleK_square hx hy hz,tripleK_square hy hz hx,tripleK_square hz hx hy]
  field_simp [(disk_pos hx).ne',(disk_pos hy).ne',(disk_pos hz).ne',sub_ne_zero.mpr hX.symm]

#print axioms allW_x
#print axioms allW_X
#print axioms physical_triple_potential
end AdS4CFT3.MABJM
