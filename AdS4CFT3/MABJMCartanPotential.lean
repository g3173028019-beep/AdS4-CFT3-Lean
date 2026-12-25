import AdS4CFT3.MABJMHiggsVector
/-! Lift the real SU(3)-symmetric scalar potential to *unequal*
real vector scalars of the same actual U(1)^2 invariant truncation.
The covariant superpotential derivatives give Fi, with the
Kähler factor squared factored out. This permits an independent
Cartan mass computation, rather than reading it from a shortened
multiplet or treating the previous symmetric slice as exhaustive.
Source: arXiv:1801.03135 (3.6),(3.13)-(3.15). -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Set Filter
open scoped Topology

def tripleP (x y z:ℝ):ℝ:=(1-x)*(1-y)*(1-z)
def tripleW (x y z X:ℝ):ℝ:=2*(x*y*z-1)+X*tripleP x y z
def tripleF (x y z X:ℝ):ℝ:=2*(x-y*z)+X*tripleP x y z
def tripleH (x y z:ℝ):ℝ:=2*(x*y*z-1)+tripleP x y z

def tripleNum (x y z X:ℝ):ℝ:=
  tripleF x y z X^2+tripleF y z x X^2+tripleF z x y X^2+
  4*X*tripleH x y z^2-3*tripleW x y z X^2

def tripleDen (x y z X:ℝ):ℝ:=2*(1-X)^2*(1-x^2)*(1-y^2)*(1-z^2)

def triplePotential (x y z X:ℝ):ℝ:=tripleNum x y z X/tripleDen x y z X

theorem triple_symmetric {t X:ℝ}(ht:|t|<1)(hx:X≠1):
    triplePotential t t t X=potential t X:=by
  have h:=abs_lt.mp ht
  have p:0<1-t^2:=by nlinarith [mul_pos (show 0<1+t by linarith [h.1]) (show 0<1-t by linarith [h.2])]
  unfold triplePotential tripleNum tripleDen tripleF tripleP tripleH tripleW potential F H W K
  have e:((sqrt (1-t^2))^3)^2=(1-t^2)^3:=by
    rw [show ((sqrt (1-t^2))^3)^2=((sqrt (1-t^2))^2)^3 by ring,sq_sqrt p.le]
  simp only [mul_pow,div_pow,one_pow,e]
  field_simp [p.ne',sub_ne_zero.mpr hx.symm]
  unfold tripleP
  ring

def cartanQ (a b:ℝ):ℝ:=a^2+a*b+b^2
def cartanC (a b:ℝ):ℝ:=a*b*(a+b)
def numBase:ℝ:=288*(15*warner+4)
def denBase:ℝ:=64*(26*warner+7)/3

def nRem (a b r:ℝ):ℝ:=
    -32*(23*warner+6)*cartanQ a b+
    32*cartanC a b*(7*warner+2)*r+
    16*(5*warner+2)*(cartanQ a b)^2/3*r^2-
    40*cartanC a b*warner*cartanQ a b/3*r^3-
    20*(cartanC a b)^2/3*r^4

def dRem (a b r:ℝ):ℝ:=
    -128*(7*warner+2)*cartanQ a b/9+
    32*cartanC a b*(9*warner+2)/9*r+
    16*(2*warner+1)*(cartanQ a b)^2/9*r^2-
    16*cartanC a b*warner*cartanQ a b/9*r^3-
    8*(cartanC a b)^2/9*r^4

theorem numerator_exact (a b r:ℝ):
    tripleNum (warner+a*r) (warner+b*r) (warner-(a+b)*r) (1/3)=numBase+r^2*nRem a b r:=by
  unfold tripleNum tripleF tripleP tripleH tripleW numBase nRem
  let q:=cartanQ a b
  let c:=cartanC a b
  change _ = _ 
  unfold cartanQ cartanC tripleP
  linear_combination
    (-4*(5*warner^4-20*warner^3+66*warner^2-236*warner+869)/3+
      40*(a^2+a*b+b^2)*(warner^2-4*warner+15)/3*r^2+
      40*a*b*(a+b)*(warner-4)/3*r^3-
      20*(a^2+a*b+b^2)^2/3*r^4)*warner_poly

theorem denominator_exact (a b r:ℝ):
    tripleDen (warner+a*r) (warner+b*r) (warner-(a+b)*r) (1/3)=denBase+r^2*dRem a b r:=by
  unfold tripleDen denBase dRem cartanQ cartanC
  linear_combination
    (-8*(warner^4-4*warner^3+12*warner^2-44*warner+167)/9+
      16*(a^2+a*b+b^2)*(warner^2-4*warner+15)/9*r^2+
      16*a*b*(a+b)*(warner-4)/9*r^3-
      8*(a^2+a*b+b^2)^2/9*r^4)*warner_poly

#print axioms triple_symmetric
#print axioms numerator_exact
#print axioms denominator_exact
end AdS4CFT3.MABJM
