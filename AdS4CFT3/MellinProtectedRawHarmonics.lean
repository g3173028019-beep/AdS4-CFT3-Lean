import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
/-!
# The two original polynomial tables in the ACR ABJM ancillary

Transcribed coefficients, with their original signs: R422pp and M4
in 3dnotebook2.nb of arXiv:2207.11138v3. σ,τ are R-symmetry
polarizations, not Mellin variables. At p=2 all six components of the
former equal minus the latter; an overall sign has not been inferred
by fitting an OPE coefficient. The paper fixes M⁴₂=M⁴ in its text.
-/
namespace AdS4CFT3.MellinProtectedRawHarmonics
noncomputable section
def den (p:ℂ):=16*(p+3)*(p+5)
def k0 (p s t:ℂ):ℂ:=
  ((((((-1)*p+(4*(s+2*t-4)))*p+(-4*s^2-24*s*t+60*s-24*t^2+112*t-99))*p+(8*(2*s^2*t-7*s^2+6*s*t^2-38*s*t+42*s+4*t^3-36*t^2+73*t-38)))*p+(-4*(4*s^2*t^2-44*s^2*t+69*s^2+8*s*t^3-124*s*t^2+338*s*t-222*s+4*t^4-80*t^3+302*t^2-356*t+118)))*p+(-32*(4*s^2*t^2-19*s^2*t+18*s^2+8*s*t^3-50*s*t^2+79*s*t-34*s+4*t^4-31*t^3+66*t^2-49*t+10)))*p+(-48*(t-1)*(s+t-1)*(5*s*t-9*s+5*t^2-10*t+1))

def fixedk0 (s t:ℂ):ℂ:=
  (t-2)*(s+t-2)*(35*s*t-100*s+35*t^2-140*t+112)/35

def first (p s t:ℂ):ℂ:=
  (((((-4*(2*s+1))*p+(4*(2*s^2+10*s*t-31*s+10*t-17)))*p+(-4*(8*s^2*t-28*s^2+16*s*t^2-128*s*t+187*s+28*t^2-134*t+126)))*p+(8*(4*s^2*t^2-44*s^2*t+69*s^2+4*s*t^3-82*s*t^2+301*s*t-281*s+12*t^3-142*t^2+356*t-250)))*p+(16*(16*s^2*t^2-76*s^2*t+72*s^2+16*s*t^3-137*s*t^2+314*s*t-205*s+42*t^3-250*t^2+446*t-238)))*p+(96*(t-1)*(5*s^2*t-9*s^2+5*s*t^2-20*s*t+19*s+12*t^2-40*t+28))

def fixedfirst (s t:ℂ):ℂ:=
  -2*(t-2)*(35*s^2*t-100*s^2+35*s*t^2-240*s*t+400*s+90*t^2-396*t+368)/35

def mixed (p s t:ℂ):ℂ:=
  (((((20)*p+(-4*(2*s*t+25*s+26*t-53)))*p+(4*(8*s^2*t+40*s^2+8*s*t^2+64*s*t-243*s+44*t^2-246*t+190)))*p+(-8*(4*s^3*t+10*s^3+8*s^2*t^2-4*s^2*t-178*s^2+4*s*t^3-2*s*t^2-327*s*t+371*s+12*t^3-182*t^2+372*t-130)))*p+(-16*(16*s^3*t+41*s^3+32*s^2*t^2+76*s^2*t-220*s^2+16*s*t^3+77*s*t^2-418*s*t+193*s+42*t^3-218*t^2+190*t-14)))*p+(-96*(s+t-1)*(5*s^2*t+13*s^2+5*s*t^2+24*s*t-9*s+12*t^2-8*t-4))

def fixedmixed (s t:ℂ):ℂ:=
  2*(s+t-2)*(35*s^2*t+90*s^2+35*s*t^2+140*s*t-324*s+90*t^2-324*t+224)/35

def twoL (p s t:ℂ):ℂ:=
  (((((4*(s-2))*p+(-4*(s^2+4*s*t-16*s-8*t+34)))*p+(4*(4*s^2*t-14*s^2+4*s*t^2-52*s*t+103*s-8*t^2+112*t-196)))*p+(-4*(4*s^2*t^2-44*s^2*t+69*s^2-40*s*t^2+264*s*t-340*s+88*t^2-456*t+440)))*p+(-16*(8*s^2*t^2-38*s^2*t+36*s^2-37*s*t^2+156*s*t-137*s+48*t^2-132*t+84)))*p+(-48*s*(t-1)*(5*s*t-9*s-16*t+28))

def fixedtwoL (s t:ℂ):ℂ:=
  (s-2)*(t-2)*(35*s*t-100*s-100*t+288)/35

def cross (p s t:ℂ):ℂ:=
  (((((-8*(s-2))*p+(8*(s^2+4*s*t-6*s-8*t+14)))*p+(-8*(8*s^2*t+6*s^2+4*s*t^2-56*s*t-39*s-8*t^2+104*t+48)))*p+(8*(4*s^3*t+10*s^3+4*s^2*t^2-80*s^2*t-135*s^2-40*s*t^2+316*s*t+428*s+88*t^2-368*t-424)))*p+(16*(16*s^3*t+41*s^3+16*s^2*t^2-136*s^2*t-268*s^2-74*s*t^2+340*s*t+542*s+96*t^2-192*t-288)))*p+(96*s*(5*s^2*t+13*s^2+5*s*t^2-26*s*t-55*s-16*t^2+32*t+48))

def fixedcross (s t:ℂ):ℂ:=
  -2*(s-2)*(35*s^2*t+90*s^2+35*s*t^2-240*s*t-396*s-100*t^2+400*t+368)/35

def twoR (p s t:ℂ):ℂ:=
  (((((4*(s-2))*p+(-4*(5*s^2+4*s*t-20*s-8*t+26)))*p+(4*(8*s^3+12*s^2*t-62*s^2+4*s*t^2-60*s*t+155*s-8*t^2+96*t-92)))*p+(-4*(4*s^4+8*s^3*t-76*s^3+4*s^2*t^2-116*s^2*t+313*s^2-40*s*t^2+368*s*t-412*s+88*t^2-280*t+120)))*p+(-16*(8*s^4+16*s^3*t-61*s^3+8*s^2*t^2-98*s^2*t+146*s^2-37*s*t^2+184*s*t-93*s+48*t^2-60*t+12)))*p+(-48*s*(s+t-1)*(5*s^2+5*s*t-17*s-16*t+4))

def fixedtwoR (s t:ℂ):ℂ:=
  (s-2)*(s+t-2)*(35*s^2+35*s*t-140*s-100*t+112)/35

def raw (p s t u v:ℂ):ℂ:=
  (k0 p s t+first p s t*u+mixed p s t*v+twoL p s t*u^2+cross p s t*u*v+twoR p s t*v^2)/den p
def stress (s t u v:ℂ):ℂ:=
  fixedk0 s t+fixedfirst s t*u+fixedmixed s t*v+fixedtwoL s t*u^2+
    fixedcross s t*u*v+fixedtwoR s t*v^2

theorem original_sign (s t u v:ℂ):raw 2 s t u v= -stress s t u v:=by
  unfold raw stress den k0 first mixed twoL cross twoR
    fixedk0 fixedfirst fixedmixed fixedtwoL fixedcross fixedtwoR
  ring
/-- General-charge harmonics before the relative minus sign fixed by
the p=2 equality of the two original polynomial bases. -/
def plus (p s t:ℂ):ℂ:=(twoL p s t+twoR p s t+cross p s t)/(6*den p)
def two (p s t:ℂ):ℂ:=(2*twoL p s t+2*twoR p s t-cross p s t)/(6*den p)
def plusN (p s t:ℂ):ℂ:=
    (-(p+3)*(p+5))*s^4
    +(2*(p+3)*(p^2+9*p+24))*s^3
    +(-p^4-22*p^3-163*p^2-450*p-420)*s^2
    +(2*(3*p^4+42*p^3+201*p^2+386*p+192))*s^1
    +(-8*p*(p+2)*(p+4)*(p+6))*s^0
def plusD (p:ℂ):ℂ:=6*(p+3)*(p+5)
theorem plus_exact (p s t:ℂ):plus p s t=plusN p s t/plusD p:=by
  unfold plus plusN plusD den twoL cross twoR
  by_cases h:p+3=0
  · rw [show p=(-3:ℂ) by linear_combination h];norm_num
  by_cases j:p+5=0
  · rw [show p=(-5:ℂ) by linear_combination j];norm_num
  field_simp <;> ring
def twoN (p s t:ℂ):ℂ:=
    (-4*(p+3)*(p+5))*s^4
    +(2*(p+3)*(4*p^2-6*p*t+21*p-30*t+18))*s^3
    +(-7*p^4+24*p^3*t-70*p^3-12*p^2*t^2+240*p^2*t-247*p^2-96*p*t^2+816*p*t-192*p-180*t^2+936*t+300)*s^2
    +(3*p^5-12*p^4*t+42*p^4+12*p^3*t^2-168*p^3*t+219*p^3+120*p^2*t^2-948*p^2*t+324*p^2+444*p*t^2-2040*p*t-164*p+576*t^2-1152*t-192)*s^1
    +(-2*p*(3*p^4-12*p^3*t+37*p^3+12*p^2*t^2-156*p^2*t+120*p^2+132*p*t^2-552*p*t+68*p+288*t^2-576*t-96))*s^0
def twoD (p:ℂ):ℂ:=12*(p+3)*(p+5)
theorem two_exact (p s t:ℂ):two p s t=twoN p s t/twoD p:=by
  unfold two twoN twoD den twoL cross twoR
  by_cases h:p+3=0
  · rw [show p=(-3:ℂ) by linear_combination h];norm_num
  by_cases j:p+5=0
  · rw [show p=(-5:ℂ) by linear_combination j];norm_num
  field_simp <;> ring

theorem plus_head {p:ℂ} (a:p+3≠0) (b:p+5≠0) (t:ℂ):
    -plus p 2 t=4*p*(p-2)/((p+3)*(p+5)):=by
  rw [plus_exact];unfold plusN plusD;field_simp <;> ring

theorem two_head {p:ℂ} (a:p+3≠0) (b:p+5≠0) (y:ℂ):
    -two p 2 ((p+2)/2-2*y)=8*(p-2)*(3*y^2-3*y+2)/(p+5):=by
  rw [two_exact];unfold twoN twoD;field_simp <;> ring

/-- Exact regular quotients at identical external charge. They give
the derivatives with respect to s without taking a derivative of
the external charge, for which no CFT analyticity is assumed. -/
theorem stress_plus (z y:ℂ):plus 2 (2+z) (2-2*y)=z*(8/35+z*(-(35*z^2-180*z+244)/210)):=by
  rw [plus_exact];unfold plusN plusD;ring
theorem stress_two (z y:ℂ):two 2 (2+z) (2-2*y)=z*(8*(3*y^2-3*y+2)/7+z*(-(420*y^2-210*y*z-240*y+35*z^2+300*z-44)/105)):=by
  rw [two_exact];unfold twoN twoD;ring

#print axioms original_sign
#print axioms two_head
end
end AdS4CFT3.MellinProtectedRawHarmonics
