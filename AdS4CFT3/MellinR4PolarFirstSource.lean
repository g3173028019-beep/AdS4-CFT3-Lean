import AdS4CFT3.MellinR4RawPolarKernel
/-! Original radial head and polar regularity in the first source component. -/
namespace AdS4CFT3.MellinR4RawPolarFacts
open MellinProtectedRawHarmonics (first)
noncomputable section
def firstAt (p y:ℂ):ℂ:=-256*y*(5*p^2*y^2+p^2*y-p^2+37*p*y^2+10*p*y-3*p+66*y^2+24*y-6)
theorem firstHead (p y:ℂ):first p 2 ((p+2)/2-2*y)=firstAt p y:=by
  unfold first firstAt;ring
theorem firstForm (p s t:ℂ):first p s t=quartic
    (0)
    (0)
    (8*(p+3)*(p-2*t+2)*(p^2-2*p*t+9*p-10*t+18))
    (-4*(p-2*t+2)*(2*p^4-6*p^3*t+27*p^3+4*p^2*t^2-62*p^2*t+133*p^2+32*p*t^2-212*p*t+296*p+60*t^2-240*t+228))
    (-4*(p-2*t+2)*(p^4-8*p^3*t+15*p^3+12*p^2*t^2-88*p^2*t+96*p^2+84*p*t^2-344*p*t+308*p+144*t^2-480*t+336)) s:=by
  unfold first quartic;ring
theorem firstCont (p t:ℂ):Continuous (fun z:ℂ=>first p (2-2*z) t):=by
  simp_rw [firstForm];exact holomorphicLine _ _ _ _ _
end
end AdS4CFT3.MellinR4RawPolarFacts
