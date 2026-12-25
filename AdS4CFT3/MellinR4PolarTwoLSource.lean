import AdS4CFT3.MellinR4RawPolarKernel
/-! Original radial head and polar regularity in the twoL source component. -/
namespace AdS4CFT3.MellinR4RawPolarFacts
open MellinProtectedRawHarmonics (twoL)
noncomputable section
def twoLAt (p y:ℂ):ℂ:=-128*y*(p-2)*(3*p*y+2*p+9*y+3)
theorem twoLHead (p y:ℂ):twoL p 2 ((p+2)/2-2*y)=twoLAt p y:=by
  unfold twoL twoLAt;ring
theorem twoLForm (p s t:ℂ):twoL p s t=quartic
    (0)
    (0)
    (-4*(p+3)*(p-2*t+2)*(p^2-2*p*t+9*p-10*t+18))
    (4*(p-2*t+2)*(p^4-2*p^3*t+14*p^3-20*p^2*t+75*p^2-74*p*t+190*p-96*t+168))
    (-8*p*(p-2*t+2)*(p^3-2*p^2*t+15*p^2-22*p*t+68*p-48*t+84)) s:=by
  unfold twoL quartic;ring
theorem twoLCont (p t:ℂ):Continuous (fun z:ℂ=>twoL p (2-2*z) t):=by
  simp_rw [twoLForm];exact holomorphicLine _ _ _ _ _
end
end AdS4CFT3.MellinR4RawPolarFacts
