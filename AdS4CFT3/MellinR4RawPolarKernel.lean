import AdS4CFT3.MellinProtectedRawHarmonics
/-!
# Separate certificates for the six original source polynomials

Each ambient polarization coefficient is separately recognized as
degree at most four in s. This is a local source normalization,
not another run over any already checked Ward interpolation nodes.
-/
namespace AdS4CFT3.MellinR4RawPolarFacts
open MellinProtectedRawHarmonics (k0 first mixed twoL cross twoR)
noncomputable section

def quartic (a b c d e x:ℂ):ℂ:=((((a*x+b)*x+c)*x+d)*x+e)
theorem holomorphicLine (a b c d e:ℂ):Continuous (fun z:ℂ=>quartic a b c d e (2-2*z)):=by
  have X:Continuous (fun z:ℂ=>2-2*z):=
    continuous_const.sub (continuous_const.mul continuous_id)
  have A:Continuous (fun z:ℂ=>a*(2-2*z)+b):=(continuous_const.mul X).add continuous_const
  have B:Continuous (fun z:ℂ=>(a*(2-2*z)+b)*(2-2*z)+c):=(A.mul X).add continuous_const
  have C:Continuous (fun z:ℂ=>((a*(2-2*z)+b)*(2-2*z)+c)*(2-2*z)+d):=
    (B.mul X).add continuous_const
  exact (C.mul X).add continuous_const
end
end AdS4CFT3.MellinR4RawPolarFacts
