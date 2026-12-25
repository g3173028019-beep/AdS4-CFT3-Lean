import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Differentiate actual static areal equations along a physical family

The fixed-areal-radius parameter derivative of the
nonlinear Einstein constraints reproduces the exact
independent static tangent rows. The angular Einstein
constraint is differentiated at zero residual, not
assumed satisfied by the tangent. The scalar momentum
and source are separately differentiated. The only
additional analytic input for the full KG row is the
standard mixed-radial/parameter derivative commutation,
which is supplied by any sufficiently regular chart.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter Complex
open scoped Topology

theorem actual_family_static_density_tangent
    {t:ℝ} {r γ D p Dr ρ ρr u:ℂ} {d dr profile:ℝ→ℂ}
    (dn:D≠0) (bg:Dr=γ*r*D*p^2) (d0:d t=D) (p0:profile t=p)
    (D1:HasDerivAt d (D*ρ) t)
    (R1:HasDerivAt dr (Dr*ρ+D*ρr) t)
    (P1:HasDerivAt profile u t)
    (H:∀ᶠ x in 𝓝 t,dr x=γ*r*d x*(profile x)^2):
    ρr=2*γ*r*p*u:=by
  have Q:=((D1.fun_mul (P1.fun_pow 2)).const_mul (γ*r))
  have A:=R1.unique (Q.congr_of_eventuallyEq (by
    filter_upwards [H] with x e
    rw [e]
    ring))
  rw [d0,p0,bg] at A
  have h:D*(ρr-2*γ*r*p*u)=0:=by linear_combination A
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left dn)

theorem actual_family_static_angular_tangent
    {t:ℝ} {K r γ D F Dr Fr U b f fr v ρ ρr:ℂ}
    {d black dr frad pot:ℝ→ℂ}
    (dn:D≠0) (d0:d t=D) (f0:black t=F) (dr0:dr t=Dr) (fr0:frad t=Fr) (U0:pot t=U)
    (D1:HasDerivAt d (D*ρ) t) (F1:HasDerivAt black f t)
    (Dr1:HasDerivAt dr (Dr*ρ+D*ρr) t) (Fr1:HasDerivAt frad fr t)
    (U1:HasDerivAt pot (2*γ*b*v) t)
    (H:∀ᶠ x in 𝓝 t,d x*(K-black x-r*frad x-r^2*pot x)-r*black x*dr x=0):
    f+r*fr+r*f*(Dr/D)+r*F*ρr+2*γ*r^2*b*v=0:=by
  have Q:=(((hasDerivAt_const t K).fun_sub F1).fun_sub (Fr1.const_mul r)).fun_sub
    (U1.const_mul (r^2))
  have A:=(D1.fun_mul Q).fun_sub ((F1.fun_mul Dr1).const_mul r)
  have X:=A.unique ((hasDerivAt_const t (0:ℂ)).congr_of_eventuallyEq (by
    filter_upwards [H] with x e
    linear_combination e))
  have BG:=H.self_of_nhds
  rw [d0,f0,dr0,fr0,U0] at BG X
  field_simp [dn]
  linear_combination ρ*BG-X

theorem actual_family_static_scalar_momentum_tangent
    {t:ℝ} {r D F p f ρ u:ℂ} {d black grad:ℝ→ℂ}
    (d0:d t=D) (f0:black t=F) (p0:grad t=p)
    (D1:HasDerivAt d (D*ρ) t) (F1:HasDerivAt black f t) (P1:HasDerivAt grad u t):
    HasDerivAt (fun s=>r^2*d s*black s*grad s)
      (r^2*(D*F*u+(D*f+D*F*ρ)*p)) t:=by
  convert (((D1.fun_mul F1).fun_mul P1).const_mul (r^2)) using 1
  · funext s
    ring
  · rw [d0,f0,p0]
    ring

theorem actual_family_static_scalar_force_tangent
    {t:ℝ} {r D b M v ρ:ℂ} {d force:ℝ→ℂ}
    (d0:d t=D) (b0:force t=b) (D1:HasDerivAt d (D*ρ) t)
    (B1:HasDerivAt force (M*v) t):
    HasDerivAt (fun s=>r^2*d s*force s) (r^2*D*(b*ρ+M*v)) t:=by
  convert ((D1.fun_mul B1).const_mul (r^2)) using 1
  · funext s
    ring
  · rw [d0,b0]
    ring

#print axioms actual_family_static_density_tangent
#print axioms actual_family_static_angular_tangent
#print axioms actual_family_static_scalar_momentum_tangent
end AdS4CFT3.Scalar.Thermal.Homogeneous
