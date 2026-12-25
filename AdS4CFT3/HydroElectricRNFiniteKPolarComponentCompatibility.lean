import AdS4CFT3.HydroElectricRNFiniteKPolarComponentShearConstraint
/-!
# Algebraic initial-value compatibility for the nonstatic tx Einstein row

Substituting the differentiated metric-invariant row and the
Maxwell temporal transport into the remaining tx residual
eliminates the component second derivative. The RN identity
f′+x H=K x and H−x H′=K+4a x² yield a single algebraic
constraint on the initial component values (Y and q a_t+w a_x)
and the physical invariants plus their first slopes. This is
the precise additional nonstatic compatibility condition that
must be satisfied by a full Einstein solution.
-/
noncomputable section
open Complex Real
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

def invariantDenD (a x:ℝ):ℝ:=c0 a-8*a*x

lemma invariantDen_deriv (a K x:ℝ):HasDerivAt (invariantDen a K) (invariantDenD a x) x:=by
  unfold invariantDen invariantDenD
  exact ((hasDerivAt_const x K).add ((hasDerivAt_id' x).const_mul (c0 a))).sub
    (((hasDerivAt_id' x).pow 2).const_mul (4*a)) |>.congr_deriv (by ring)

lemma invariantDen_background (a K x:ℝ):
    fp a x+x*invariantDen a K x=K*x ∧
    invariantDen a K x-x*invariantDenD a x=K+4*a*x^2:=by
  unfold fp invariantDen invariantDenD c0
  constructor <;>ring

/-- True derivative of S′=x H(xΦ−Y)/f. -/
def predictedSumSecond (x f fp H Hd Φ Φd:ℂ) (P:ComponentPoint) (D:ComponentSlope):ℂ:=
  ((H+x*Hd)*f-x*H*fp)/f^2*(x*Φ-P.Y)+x*H/f*(Φ+x*Φd-D.Y)

/-- Frequency-independent algebraic initial row, derived from
the nonstatic Einstein mixed component. -/
def txInitialResidual (a K μ q w x f H Hd Φ Φd A Ad:ℂ)
    (P:ComponentPoint) (D:ComponentSlope):ℂ:=
  x*(Hd*Φ+H*Φd)-K/2*D.S-H*Ad/μ-H*(a/μ)*q/f*compElectric q w P+4*(a/μ)*x*A

theorem tx_compatibility_initial {a K μ q w x f fp H Hd Φ Φd A Ad:ℂ}
    (μ0:μ≠0) (f0:f≠0) (x0:x≠0)
    (Kq:K=a*q^2) (C:fp+x*H=K*x) (E:H-x*Hd=K+4*a*x^2)
    (P:ComponentPoint) (D:ComponentSlope)
    (sd:D.S=sumSlope x f H Φ P)
    (yd:D.Y=transverseMetricSlope a μ q w f D.S Ad P):
    txCompatibility a μ q x f fp P D (predictedSumSecond x f fp H Hd Φ Φd P D) A=
      x*txInitialResidual a K μ q w x f H Hd Φ Φd A Ad P D:=by
  unfold txCompatibility predictedSumSecond txInitialResidual
  rw [yd,sd]
  unfold sumSlope transverseMetricSlope
  rw [←Kq]
  rw [show K=H-x*Hd-4*a*x^2 by linear_combination -E]
  have e:fp=(H-x*Hd-4*a*x^2)*x-x*H:=by
    linear_combination C-x*E
  rw [e]
  field_simp [μ0,f0,x0]
  ring

theorem tx_initial_iff {a K μ q w x f fp H Hd Φ Φd A Ad:ℂ}
    (μ0:μ≠0) (f0:f≠0) (x0:x≠0)
    (Kq:K=a*q^2) (C:fp+x*H=K*x) (E:H-x*Hd=K+4*a*x^2)
    (P:ComponentPoint) (D:ComponentSlope)
    (sd:D.S=sumSlope x f H Φ P)
    (yd:D.Y=transverseMetricSlope a μ q w f D.S Ad P):
    txCompatibility a μ q x f fp P D (predictedSumSecond x f fp H Hd Φ Φd P D) A=0 ↔
      txInitialResidual a K μ q w x f H Hd Φ Φd A Ad P D=0:=by
  rw [tx_compatibility_initial μ0 f0 x0 Kq C E P D sd yd]
  exact mul_eq_zero.trans (or_iff_right x0)

/-- At hot finite nonzero physical momentum the nonstatic
compatibility uniquely fixes q a_t+w a_x given the invariant
and metric sum slopes. The remaining boundary-gauge directions
are not being fixed by this equation. -/
theorem tx_initial_electric_fix {a K μ q w x f H Hd Φ Φd A Ad:ℂ}
    (a0:a≠0) (μ0:μ≠0) (q0:q≠0) (f0:f≠0) (H0:H≠0)
    (P:ComponentPoint) (D:ComponentSlope):
    txInitialResidual a K μ q w x f H Hd Φ Φd A Ad P D=0 ↔
    compElectric q w P=f/(H*(a/μ)*q)*
      (x*(Hd*Φ+H*Φd)-K/2*D.S-H*Ad/μ+4*(a/μ)*x*A):=by
  have n:H*(a/μ)*q≠0:=mul_ne_zero (mul_ne_zero H0 (div_ne_zero a0 μ0)) q0
  unfold txInitialResidual
  constructor
  · intro e
    field_simp [n,f0,μ0,H0,a0,q0] at e ⊢
    linear_combination (norm:=ring) -e
  · intro e
    rw [e]
    field_simp [n,f0,μ0,H0,a0,q0] <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

