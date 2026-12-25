import AdS4CFT3.MellinR4RawPolarKernel
/-! Original radial head and polar regularity in the twoR source component. -/
namespace AdS4CFT3.MellinR4RawPolarFacts
open MellinProtectedRawHarmonics (twoR)
noncomputable section
def twoRAt (p y:ℂ):ℂ:=-128*(p-2)*(y-1)*(3*p*y-5*p+9*y-12)
theorem twoRHead (p y:ℂ):twoR p 2 ((p+2)/2-2*y)=twoRAt p y:=by
  unfold twoR twoRAt;ring
theorem twoRForm (p s t:ℂ):twoR p s t=quartic
    (-16*(p+3)*(p+5))
    (16*(p+3)*(2*p^2-2*p*t+13*p-10*t+22))
    (-4*(5*p^4-12*p^3*t+62*p^3+4*p^2*t^2-116*p^2*t+313*p^2+32*p*t^2-392*p*t+584*p+60*t^2-456*t+252))
    (4*(p^5-4*p^4*t+20*p^4+4*p^3*t^2-60*p^3*t+155*p^3+40*p^2*t^2-368*p^2*t+412*p^2+148*p*t^2-736*p*t+372*p+192*t^2-240*t+48))
    (-8*p*(p-2*t+2)*(p^3-2*p^2*t+11*p^2-22*p*t+24*p-48*t+12)) s:=by
  unfold twoR quartic;ring
theorem twoRCont (p t:ℂ):Continuous (fun z:ℂ=>twoR p (2-2*z) t):=by
  simp_rw [twoRForm];exact holomorphicLine _ _ _ _ _
end
end AdS4CFT3.MellinR4RawPolarFacts
