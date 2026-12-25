import AdS4CFT3.MellinR4RawPolarKernel
/-! Original radial head and polar regularity in the mixed source component. -/
namespace AdS4CFT3.MellinR4RawPolarFacts
open MellinProtectedRawHarmonics (mixed)
noncomputable section
def mixedAt (p y:ℂ):ℂ:=256*(y-1)*(5*p^2*y^2-11*p^2*y+5*p^2+37*p*y^2-84*p*y+44*p+66*y^2-156*y+84)
theorem mixedHead (p y:ℂ):mixed p 2 ((p+2)/2-2*y)=mixedAt p y:=by
  unfold mixed mixedAt;ring
theorem mixedForm (p s t:ℂ):mixed p s t=quartic
    (0)
    (-16*(p+3)*(2*p*t+5*p+10*t+26))
    (16*(2*p^3*t+10*p^3-4*p^2*t^2+2*p^2*t+89*p^2-32*p*t^2-76*p*t+220*p-60*t^2-192*t+132))
    (-4*(2*p^4*t+25*p^4-8*p^3*t^2-64*p^3*t+243*p^3+8*p^2*t^3-4*p^2*t^2-654*p^2*t+742*p^2+64*p*t^3+308*p*t^2-1672*p*t+772*p+120*t^3+744*t^2-984*t+120))
    (4*(p-2*t+2)*(5*p^4-16*p^3*t+43*p^3+12*p^2*t^2-128*p^2*t+104*p^2+84*p*t^2-280*p*t+52*p+144*t^2-96*t-48)) s:=by
  unfold mixed quartic;ring
theorem mixedCont (p t:ℂ):Continuous (fun z:ℂ=>mixed p (2-2*z) t):=by
  simp_rw [mixedForm];exact holomorphicLine _ _ _ _ _
end
end AdS4CFT3.MellinR4RawPolarFacts
