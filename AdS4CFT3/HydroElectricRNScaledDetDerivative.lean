import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
/-! At a genuine source zero, exact change of determinant derivative
under a nonzero ratio scale and an analytic denominator. -/
noncomputable section
open Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius

lemma scaled_affine_derivative_at_zero {f:ℂ→ℂ} {k b ell:ℂ}
    (K:k≠0) (B:b-ell≠0)
    (A:DifferentiableAt ℂ f (ell*k)) (Z:f (ell*k)=0):
    deriv f (ell*k)=k*(b-ell)*deriv (fun z=>f (z*k)/k^2/(b-z)) ell:=by
  have HD:HasDerivAt f (deriv f (ell*k)) (ell*k):=A.hasDerivAt
  have Kd:HasDerivAt (fun w:ℂ=>w*k) k ell:=by
    simpa only [one_mul] using (hasDerivAt_id' ell).mul_const k
  have T:HasDerivAt (fun w:ℂ=>f (w*k)/k^2) (deriv f (ell*k)*k/k^2) ell:=
    (HD.comp ell Kd).div_const _
  have V:HasDerivAt (fun w:ℂ=>b-w) (-1) ell:=by
    simpa only [zero_sub] using (hasDerivAt_const ell b).fun_sub (hasDerivAt_id' ell)
  have H:=T.fun_div V B
  try dsimp only at H
  rw [Z,zero_div,zero_mul,sub_zero] at H
  rw [H.deriv]
  field_simp [K,B]

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
