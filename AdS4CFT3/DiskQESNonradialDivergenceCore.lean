import AdS4CFT3.DiskQESNonradialCurrentCubic

/-!
# Actual derivative of the nonlinear area current and cubic Euler response

Pointwise expansion of a flux alone need not imply expansion of its
divergence. For differentiable weighted current A and geometric norm
K, differentiate the exact nonlinear momentum εA/sqrt(1+ε²K)
first. The cubic coefficient of its *derivative* is
−(A'K+A K')/2. This justifies the cubic mean-curvature source as the
true derivative of the cubic current, not an assumed commutation of
the asymptotic limit and the spatial derivative.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES

def currentProfile (eps : ℝ) (A Q : ℝ→ℝ) (x : ℝ) := eps*A x/sqrt (1+eps^2*Q x)
def cubicProfile (A Q : ℝ→ℝ) (x : ℝ) := -(A x*Q x)/2

theorem actual_current_spatial_derivative {A Q : ℝ→ℝ} {a k x : ℝ}
    (HA : HasDerivAt A a x) (HQ : HasDerivAt Q k x) (N : 0≤Q x) (eps : ℝ) :
    HasDerivAt (currentProfile eps A Q)
      (eps*a/sqrt (1+eps^2*Q x)-eps^3*A x*k/(2*(sqrt (1+eps^2*Q x))^3)) x := by
  let d:=sqrt (1+eps^2*Q x)
  have B : 0<d:=sqrt_pos.mpr (by positivity)
  have C : 0<1+eps^2*Q x:=by positivity
  have D:=((HQ.const_mul (eps^2)).const_add 1).sqrt C.ne'
  unfold currentProfile
  apply ((HA.const_mul eps).fun_div D B.ne').congr_deriv
  change (eps*a*d-eps*A x*(eps^2*k/(2*d)))/d^2=
      eps*a/d-eps^3*A x*k/(2*d^3)
  field_simp [B.ne'] <;> ring

theorem actual_cubic_spatial_derivative {A Q : ℝ→ℝ} {a k x : ℝ}
    (HA : HasDerivAt A a x) (HQ : HasDerivAt Q k x) :
    HasDerivAt (cubicProfile A Q) (-(a*Q x+A x*k)/2) x := by
  unfold cubicProfile
  exact ((HA.fun_mul HQ).neg).div_const 2

#print axioms actual_current_spatial_derivative
end AdS4CFT3.DiskQES
