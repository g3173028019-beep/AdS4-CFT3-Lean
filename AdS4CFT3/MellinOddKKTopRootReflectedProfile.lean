import AdS4CFT3.MellinOddKKTopRootProfileConvolution
/-!
# Reflection of the original highest-wave signed profile

The auxiliary negative-beta moments reduce to ratios of
strictly positive rising products in the physical domain.
This uses the exact finite reflection, never analytic
continuation of a beta density.
-/
namespace AdS4CFT3.MellinOddKKTopRootReflectedProfile
open MellinOddKKTopRootSignedRatio (alpha)
open MellinOddKKScalarTopRoot (scalar)
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (reflected positive)
noncomputable section

theorem exact {A:ℚ} (hA:1<A) (j d:ℕ):
    let J:=2*j
    scalar A J d=poch (A+J) d^2*poch (2*A+J-1) J/
      (poch A d^2*poch (2*A+2*d+J-1) J):=by
  let J:=2*j
  have E:(-1:ℚ)^J=1:=by unfold J;rw [pow_mul];norm_num
  change scalar A J d=_
  rw [MellinOddKKTopRootProfileConvolution.signedProfile hA J d,E,one_mul]
  have R:poch (alpha A J d) d=(-1:ℚ)^d*poch (A+J) d:=by
    rw [show alpha A J d=1-(A+J)-d by unfold alpha;ring,reflected]
  have S:poch (2*alpha A J d+2*d) J=(-1:ℚ)^J*poch (2*A+J-1) J:=by
    rw [show 2*alpha A J d+2*d=1-(2*A+J-1)-J by unfold alpha;ring,reflected]
  have T:poch (2*alpha A J d) J=(-1:ℚ)^J*poch (2*A+2*d+J-1) J:=by
    rw [show 2*alpha A J d=1-(2*A+2*d+J-1)-J by unfold alpha;ring,reflected]
  rw [R,S,T,E,one_mul,one_mul,mul_pow,←pow_mul,mul_comm d 2,pow_mul]
  norm_num [J]

#print axioms exact
end
end AdS4CFT3.MellinOddKKTopRootReflectedProfile
