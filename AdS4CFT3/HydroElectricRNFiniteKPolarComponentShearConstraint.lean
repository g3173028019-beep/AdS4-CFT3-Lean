import AdS4CFT3.HydroElectricRNFiniteKPolarActualLocalComponents
/-!
# Remaining Einstein tx dynamical row under polar reconstruction

Expose the first nontrivial residual of the five independent
dynamical Einstein rows, rather than assume that the six-component
transport implies them. The EJL (3.21) mixed metric row factors
by w and a single real-space radial compatibility expression.
At zero frequency the mixed dynamical row follows automatically
from the reconstructed Maxwell and radial-constraint transport.
For nonzero frequency the exact compatibility condition must
still be enforced or derived from the other equations.
-/
noncomputable section
open Complex Real
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

def fppRN (a x:ℝ):ℝ:= -6*(1+a)*x+12*a*x^2
lemma fppRN_deriv (a x:ℝ):HasDerivAt (fp a) (fppRN a x) x:=by
  unfold fp fppRN
  convert (((hasDerivAt_id' x).pow 2).const_mul (-3*(1+a))).add
    (((hasDerivAt_id' x).pow 3).const_mul (4*a)) using 1 <;>ring

lemma shear_curvature {a x:ℝ} (x0:x≠0):
    fppRN a x-2*fp a x/x=4*a*x^2:=by
  unfold fppRN fp
  field_simp [x0]
  ring

/-- EJL (3.21) after r=1/x and division by the nonzero f
and common radial powers. -/
def txEinsteinResidual (a μ q w x f:ℂ) (P:ComponentPoint)
    (D:ComponentSlope) (Xdd:ℂ):ℂ:=
  Xdd-2*D.X/x+a*q*w/f*P.Y-4*(a/μ)*x^2*D.axField

/-- The derivative of the already exact radial constraint (3.23)
fixes the second derivative of h^x_t in terms of S′ and S″. -/
def predictedTxSecond (q w f fp fpp:ℂ) (P:ComponentPoint)
    (D:ComponentSlope) (Sdd:ℂ):ℂ:=
  fpp/f*(P.X+w/(2*q)*P.S)-w/(2*q)*fp/f*D.S-w/q*Sdd

def txCompatibility (a μ q x f fp:ℂ) (P:ComponentPoint)
    (D:ComponentSlope) (Sdd A:ℂ):ℂ:=
  f*Sdd+(fp/2-2*f/x)*D.S-(a*q^2+4*a*x^2)*P.Y+
    4*(a/μ)*x^2*A

theorem tx_residual_factor {a μ q w x f fp fpp A Sdd:ℂ}
    (μ0:μ≠0) (q0:q≠0) (x0:x≠0) (f0:f≠0)
    (curv:fpp-2*fp/x=4*a*x^2) (P:ComponentPoint) (D:ComponentSlope)
    (tx:D.X=txSlope q w f fp D.S P)
    (ax:D.axField=aLongSlope μ q w f A P):
    txEinsteinResidual a μ q w x f P D (predictedTxSecond q w f fp fpp P D Sdd)=
      -w/(q*f)*txCompatibility a μ q x f fp P D Sdd A:=by
  unfold txEinsteinResidual predictedTxSecond txCompatibility
  rw [tx,ax]
  unfold txSlope aLongSlope
  rw [show fpp=4*a*x^2+2*fp/x by linear_combination curv]
  field_simp [μ0,q0,x0,f0]
  ring

theorem tx_static_automatic {a μ q x f fp fpp A Sdd:ℂ}
    (μ0:μ≠0) (q0:q≠0) (x0:x≠0) (f0:f≠0) (curv:fpp-2*fp/x=4*a*x^2)
    (P:ComponentPoint) (D:ComponentSlope)
    (tx:D.X=txSlope q 0 f fp D.S P)
    (ax:D.axField=aLongSlope μ q 0 f A P):
    txEinsteinResidual a μ q 0 x f P D (predictedTxSecond q 0 f fp fpp P D Sdd)=0:=by
  rw [tx_residual_factor μ0 q0 x0 f0 curv P D tx ax]
  simp

theorem tx_nonstatic_compatibility {a μ q w x f fp fpp A Sdd:ℂ}
    (μ0:μ≠0) (q0:q≠0) (w0:w≠0) (x0:x≠0) (f0:f≠0)
    (curv:fpp-2*fp/x=4*a*x^2)
    (P:ComponentPoint) (D:ComponentSlope)
    (tx:D.X=txSlope q w f fp D.S P)
    (ax:D.axField=aLongSlope μ q w f A P):
    txEinsteinResidual a μ q w x f P D (predictedTxSecond q w f fp fpp P D Sdd)=0 ↔
      txCompatibility a μ q x f fp P D Sdd A=0:=by
  rw [tx_residual_factor μ0 q0 x0 f0 curv P D tx ax]
  exact mul_eq_zero.trans (or_iff_right (div_ne_zero (neg_ne_zero.mpr w0) (mul_ne_zero q0 f0)))

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

