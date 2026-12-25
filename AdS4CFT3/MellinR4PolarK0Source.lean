import AdS4CFT3.MellinR4RawPolarKernel
/-! Original radial head and polar regularity in the k0 source component. -/
namespace AdS4CFT3.MellinR4RawPolarFacts
open MellinProtectedRawHarmonics (k0)
noncomputable section
def k0At (p y:ℂ):ℂ:=-64*y*(y-1)*(4*p^2*y^2-4*p^2*y-3*p^2+32*p*y^2-32*p*y-20*p+60*y^2-60*y-36)
theorem k0Head (p y:ℂ):k0 p 2 ((p+2)/2-2*y)=k0At p y:=by
  unfold k0 k0At;ring
theorem k0Form (p s t:ℂ):k0 p s t=quartic
    (0)
    (0)
    (-4*(p+3)*(p-2*t+2)*(p^2-2*p*t+9*p-10*t+18))
    (4*(p-2*t+2)*(p^4-4*p^3*t+13*p^3+4*p^2*t^2-42*p^2*t+58*p^2+32*p*t^2-138*p*t+106*p+60*t^2-144*t+60))
    (-(p-2*t+2)^2*(p^4-4*p^3*t+12*p^3+4*p^2*t^2-40*p^2*t+47*p^2+32*p*t^2-124*p*t+68*p+60*t^2-120*t+12)) s:=by
  unfold k0 quartic;ring
theorem k0Cont (p t:ℂ):Continuous (fun z:ℂ=>k0 p (2-2*z) t):=by
  simp_rw [k0Form];exact holomorphicLine _ _ _ _ _
end
end AdS4CFT3.MellinR4RawPolarFacts
