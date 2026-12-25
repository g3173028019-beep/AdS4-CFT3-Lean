import AdS4CFT3.MellinMixedLoop
/-! # Genuine M-theory R⁴ contact Witten tensors for 2222 and 2244
Factorized crossed-orbit forms of the degree-four supersymmetric Mellin
vertices of Alday–Chester–Raj arXiv:2107.10274 §2.3 and ancillary R⁴ data.
The curvature bookkeeping parameter e separates the flat symbol (e=0)
from the AdS vertex (e=1). The Wilson coefficient is not built in. -/
namespace AdS4CFT3.MellinR4Vertex
open MellinWard Real
noncomputable section
def aa (e s t u:ℂ):=(t-2*e)*(u-2*e)*(-35*t*u-100*e*s+112*e^2)/35
def ab (e s t u:ℂ):=2*(s-2*e)*((100*e-35*s)*t*u+90*e*s^2-396*e^2*s+368*e^3)/35
def two (e s t:ℂ):Quad ℂ:=
  let u:=4*e-s-t
  ⟨aa e s t u,ab e t s u,ab e u s t,aa e u s t,ab e s t u,aa e t s u⟩
def ba (e s t u:ℂ):=(t-3*e)*(u-3*e)*(-63*t*u-245*e*s+515*e^2)/63
def bb (e s t u:ℂ):=2*(t-3*e)*((245*e-63*t)*s*u+7*e*s*t-25*e^2*s+168*e*t^2-944*e^2*t+1080*e^3)/63
def bc (e s t:ℂ):= -(s-4*e)*(t-3*e)*(63*s*t-245*e*s-168*e*t+660*e^2)/63
def bd (e s t u:ℂ):=2*(s-4*e)*((168*e-63*s)*t*u+161*e*s^2-629*e^2*s+408*e^3)/63
def four (e s t:ℂ):Quad ℂ:=
  let u:=6*e-s-t
  ⟨ba e s t u,bb e s t u,bb e s u t,bc e s t,bd e s t u,bc e s u⟩
def swap (A:Quad ℂ):Quad ℂ:=⟨A.xx,A.xz,A.xy,A.zz,A.yz,A.yy⟩
theorem crossing (e s t:ℂ):two e s (4*e-s-t)=swap (two e s t) ∧
    four e s (6*e-s-t)=swap (four e s t) ∧ two e t s=MellinWardCertificate.flip (two e s t):=by
  constructor
  · unfold two swap aa ab;congr 1 <;>ring
  constructor
  · unfold four swap ba bb bc bd;congr 1 <;>ring
  · unfold two MellinWardCertificate.flip aa ab;congr 1 <;>ring
def symbol (s t x y z:ℂ):=let u:= -s-t;-(t*u*x+s*t*y+s*u*z)^2
theorem flat (s t x y z:ℂ):eval (two 0 s t) x y z=symbol s t x y z ∧ eval (four 0 s t) x y z=symbol s t x y z:=by
  constructor <;>simp only [eval,two,four,aa,ab,ba,bb,bc,bd,symbol] <;>ring
theorem homogeneous (r e s t x y z:ℂ):
    eval (two (r*e) (r*s) (r*t)) x y z=r^4*eval (two e s t) x y z ∧
    eval (four (r*e) (r*s) (r*t)) x y z=r^4*eval (four e s t) x y z:=by
  constructor <;>simp only [eval,two,four,aa,ab,ba,bb,bc,bd] <;>ring
def times (c:ℂ)(A:Quad ℂ):Quad ℂ:=⟨c*A.xx,c*A.xy,c*A.xz,c*A.yy,c*A.yz,c*A.zz⟩
/-- Shift t→t−1, u→u−1 for the mixed Mellin external legs. The remaining
difference of Gamma densities is exactly the polynomial factor 1−s/2. -/
def mixed (s t:ℂ):Quad ℂ:=times (1-s/2) (four 1 s (1+t))
theorem density (s t u:ℂ)(hs:1-s/2≠0):
    Complex.Gamma (2-s/2)*Complex.Gamma (1-s/2)*Complex.Gamma (3/2-(t+1)/2)^2*Complex.Gamma (3/2-(u+1)/2)^2=
    (1-s/2)*MellinWardKinematics.kernel s t u:=by
  rw [show (2:ℂ)-s/2=(1-s/2)+1 by ring,Complex.Gamma_add_one _ hs,
    show (3:ℂ)/2-(t+1)/2=1-t/2 by ring,show (3:ℂ)/2-(u+1)/2=1-u/2 by ring]
  unfold MellinWardKinematics.kernel;ring
#print axioms flat
end
end AdS4CFT3.MellinR4Vertex
