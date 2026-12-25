import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
/-! ## The finite-temperature axial radial equation, in EF inverse radius

The spectral/charge map above is applied to the actual finite-temperature
A.9 equation. Both the reciprocal-radius Jacobian and the retarded
tortoise factor are explicit; in particular the odd UV derivative is
P−sV, not P.
-/
noncomputable section
open Complex
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal.Odd
namespace Operator

def f (a u:ℂ):ℂ:=1-(1+a)*u^3+a*u^4
def fp (a u:ℂ):ℂ:= -3*(1+a)*u^2+4*a*u^3
def V (a K c u:ℂ):ℂ:=K-c*u+4*a*u^2

/-- Evaluate the original differential operator in R (A.9), using
R=1/u, d_R=−u²d_u and d²_R=u⁴d²_u+2u³d_u. -/
def radialR (a K cR om u y p z:ℂ):ℂ:=
  let R:=u⁻¹
  let F:=f a u
  let FR:= -u^2*fp a u
  let PR:= -u^2*p
  let ZR:=u^4*z+2*u^3*p
  (2*R*F+R^2*FR)*PR+R^2*F*ZR+
    (R*FR+om^2/(R^2*F)-K/R^2-cR/R^3)*y

def schwarz (a K c om u y p z:ℂ):ℂ:=
  f a u*z+fp a u*p+(om^2/f a u-V a K c u)*y
def ingoing (a K c s u y p z:ℂ):ℂ:=
  f a u*z+(fp a u-2*s)*p-V a K c u*y

theorem inverse_radius {a K c cR om u:ℂ} (u0:u≠0) (f0:f a u≠0)
    (sum:c+cR=3*(1+a)) (y p z:ℂ):
    radialR a K cR om u y p z=u^2*schwarz a K c om u y p z:=by
  have cr:cR=3*(1+a)-c:=by linear_combination (norm:=ring) sum
  rw [cr];unfold radialR schwarz;dsimp only;unfold V fp;field_simp [u0,f0] <;> ring

theorem schwarz_phase (F Fp s Y P Z:ℂ) (fn:F≠0):
    let dY:=P-s/F*Y
    let ddY:=Z-2*s/F*P+(s^2+s*Fp)/F^2*Y
    F*ddY+Fp*dY-s^2/F*Y=F*Z+(Fp-2*s)*P:=by
  dsimp only;field_simp [fn];ring

theorem radial_map {a K c cR om s u:ℂ} (u0:u≠0) (f0:f a u≠0)
    (sum:c+cR=3*(1+a)) (freq:om^2= -s^2) (Y P Z E:ℂ):
    radialR a K cR om u (E*Y) (E*(P-s/(f a u)*Y))
      (E*(Z-2*s/(f a u)*P+(s^2+s*(fp a u))/(f a u)^2*Y))=
      u^2*E*ingoing a K c s u Y P Z:=by
  rw [inverse_radius u0 f0 sum];unfold schwarz ingoing;rw [freq]
  have h:=schwarz_phase (f a u) (fp a u) s Y P Z f0
  dsimp only at h;linear_combination (norm:=ring) (u^2*E)*h

/-- A holomorphic retarded radial scalar is differentiated in a real
exterior coordinate; analyticity in complex frequency is separate. -/
theorem actual_phase_derivative {x:ℝ} {s:ℂ} {r:ℝ→ℂ} {Y:ℝ→ℂ} {P F:ℂ}
    (dr:HasDerivAt r F⁻¹ x) (dy:HasDerivAt Y P x):
    HasDerivAt (fun v=>Complex.exp (-s*r v)*Y v)
      (Complex.exp (-s*r x)*(P-s/F*Y x)) x:=by
  apply (((dr.const_mul (-s)).cexp).fun_mul dy).congr_deriv
  rw [div_eq_mul_inv];ring

theorem uv_derivative {s A B:ℂ} {r Y:ℝ→ℂ} (zero:r 0=0)
    (one:HasDerivAt r 1 0) (val:Y 0=A) (der:HasDerivAt Y B 0):
    HasDerivAt (fun v=>Complex.exp (-s*r v)*Y v) (B-s*A) 0:=by
  have D:=actual_phase_derivative (F:=1) (s:=s) (by simpa only [inv_one] using one) der
  simpa [zero,val] using D

end Operator
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal.Odd
