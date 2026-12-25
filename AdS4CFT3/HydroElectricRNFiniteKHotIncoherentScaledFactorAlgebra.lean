import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
/-! Exact finite nonzero momentum factor algebra with opaque scalar inputs; the physical module supplies the RN root and shift identities. -/
noncomputable section
open Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro

lemma negative_scaled_factor_algebra {k p a c0 g b cK s G:ℂ}
    (k0:k≠0) (p0:p≠0) (a0:a≠0) (c00:c0≠0)
    (gEq:g=4*a/c0) (bEq:b=k*(-p/(8*a))) (cEq:cK= -4*a/p):
    k*(-p/(8*a)+g*((p-c0)/k)/p-(G+g)/k)=b+cK-G∧
    k^2*(-p/(8*a)*((G+g)/k)+((p-c0)/k)/(2*c0)-(s/k)^2)=b*G-k/2-s^2:=by
  rw [gEq,bEq,cEq]
  constructor <;>field_simp [k0,p0,a0,c00] <;>ring

lemma negative_scaled_product_cancel {k den num D N P:ℂ} (k0:k≠0)
    (dn:k^2*den=D) (nm:k*num=N) (H:D*P=N):
    den*(k*P)=num:=by
  apply (mul_right_inj' k0).mp
  calc
    k*(den*(k*P))=(k^2*den)*P:=by ring
    _ = _:=by rw [dn,H,nm]

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
