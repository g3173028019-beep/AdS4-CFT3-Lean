import AdS4CFT3.MellinR4RawPolarKernel
/-! Original radial head and polar regularity in the cross source component. -/
namespace AdS4CFT3.MellinR4RawPolarFacts
open MellinProtectedRawHarmonics (cross)
noncomputable section
def crossAt (p y:ℂ):ℂ:=256*(p-2)*(3*p*y^2-3*p*y+p+9*y^2-9*y+6)
theorem crossHead (p y:ℂ):cross p 2 ((p+2)/2-2*y)=crossAt p y:=by
  unfold cross crossAt;ring
theorem crossForm (p s t:ℂ):cross p s t=quartic
    (0)
    (16*(p+3)*(2*p*t+5*p+10*t+26))
    (8*(p^4-8*p^3*t-6*p^3+4*p^2*t^2-80*p^2*t-135*p^2+32*p*t^2-272*p*t-536*p+60*t^2-312*t-660))
    (-8*(p^5-4*p^4*t+6*p^4+4*p^3*t^2-56*p^3*t-39*p^3+40*p^2*t^2-316*p^2*t-428*p^2+148*p*t^2-680*p*t-1084*p+192*t^2-384*t-576))
    (16*p*(p^4-4*p^3*t+7*p^3+4*p^2*t^2-52*p^2*t-24*p^2+44*p*t^2-184*p*t-212*p+96*t^2-192*t-288)) s:=by
  unfold cross quartic;ring
theorem crossCont (p t:ℂ):Continuous (fun z:ℂ=>cross p (2-2*z) t):=by
  simp_rw [crossForm];exact holomorphicLine _ _ _ _ _
end
end AdS4CFT3.MellinR4RawPolarFacts
