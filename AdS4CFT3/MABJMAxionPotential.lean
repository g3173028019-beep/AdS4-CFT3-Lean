import AdS4CFT3.MABJMCartanGradient
/-! The full potential for the three complex vector multiplet scalars,
in real and imaginary coordinates, and a fixed radial hyperscalar X.
Source: arXiv:1801.03135 (3.12). The imaginary parts enter both
|z_i|² and (z_j−bar z_j)(z_k−bar z_k); dropping the latter would
give incorrect axionic masses. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Set Filter
open scoped Topology

def norm2 (x a:ℝ):ℝ:=x^2+a^2
def complexDen (x y z a b c X:ℝ):ℝ:=(1-X)^2*(1-norm2 x a)*(1-norm2 y b)*(1-norm2 z c)
def complexNum (x y z a b c X:ℝ):ℝ:=
    2*(3*(1-norm2 x a)*(1-norm2 y b)*(1-norm2 z c)-
      2*((1-norm2 y b)*(1-norm2 z c)+(1-norm2 z c)*(1-norm2 x a)+(1-norm2 x a)*(1-norm2 y b)))+
    2*X*(4+4*norm2 x a*norm2 y b*norm2 z c-8*x*y*z+
      4*((1+norm2 x a)*b*c+(1+norm2 y b)*c*a+(1+norm2 z c)*a*b))
def complexPotential (x y z a b c X:ℝ):ℝ:=complexNum x y z a b c X/complexDen x y z a b c X

theorem real_restriction (x y z X:ℝ):
    complexPotential x y z 0 0 0 X=triplePotential x y z X:=by
  have n:tripleNum x y z X=2*complexNum x y z 0 0 0 X:=by
    unfold tripleNum tripleW tripleF tripleH tripleP complexNum norm2
    ring
  have d:tripleDen x y z X=2*complexDen x y z 0 0 0 X:=by unfold tripleDen complexDen norm2;ring
  unfold complexPotential triplePotential
  rw [n,d]
  ring

def pairSum (a b c:ℝ):ℝ:=a*b+a*c+b*c
def squaredPair (a b c:ℝ):ℝ:=a^2*b^2+a^2*c^2+b^2*c^2
def mixedPair (a b c:ℝ):ℝ:=a^2*b*c+a*b^2*c+a*b*c^2
def axNRem (a b c r:ℝ):ℝ:=
    16*((32*warner+9)*chargeNorm a b c-2*warner*pairSum a b c)/3+
    8*((5*warner+2)*squaredPair a b c+mixedPair a b c)/3*r^2-
    10*a^2*b^2*c^2/3*r^4
def axDRem (a b c r:ℝ):ℝ:=
    16*(4*warner+1)*chargeNorm a b c/3+
    8*(2*warner+1)*squaredPair a b c/9*r^2-
    4*a^2*b^2*c^2/9*r^4

theorem ax_num (a b c r:ℝ):
    complexNum warner warner warner (a*r) (b*r) (c*r) (1/3)=numBase/2+r^2*axNRem a b c r:=by
  unfold complexNum norm2 numBase axNRem chargeNorm pairSum squaredPair mixedPair
  linear_combination
    (-2*(5*warner^4-20*warner^3+66*warner^2-236*warner+869)/3-
      2*((5*warner^2-20*warner+69)*(a^2+b^2+c^2)-4*(a*b+a*c+b*c))/3*r^2-
      10*(a^2*b^2+a^2*c^2+b^2*c^2)/3*r^4)*warner_poly

theorem ax_den (a b c r:ℝ):
    complexDen warner warner warner (a*r) (b*r) (c*r) (1/3)=denBase/2+r^2*axDRem a b c r:=by
  unfold complexDen norm2 denBase axDRem chargeNorm squaredPair
  linear_combination
    (-4*(warner^4-4*warner^3+12*warner^2-44*warner+167)/9-
      4*(a^2+b^2+c^2)*(warner^2-4*warner+13)/9*r^2-
      4*(a^2*b^2+a^2*c^2+b^2*c^2)/9*r^4)*warner_poly

#print axioms real_restriction
#print axioms ax_num
#print axioms ax_den
end AdS4CFT3.MABJM
