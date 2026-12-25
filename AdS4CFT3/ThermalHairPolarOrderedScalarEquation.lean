import AdS4CFT3.ThermalHairPolarScalarVariation
import AdS4CFT3.ThermalHairShearOrderedBackground

/-!
# Physical scalar equation on the original thermal path, not a new background

The background-flux cancellation required by the even KG equation is
proved from QArealExterior.kg on the archived nonlinear solution. The
coefficients are the original D,F,φ, and the original BF potential V′
is differentiated, giving V″=−9/4+3gφ² rather than a constant BF mass.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal
open Set Filter
open scoped Topology

theorem qPolar_background_flux {g γ R : ℝ} {M χ φ : ℝ→ℝ}
    (A : QArealExterior g γ R M χ φ) {r : ℝ} (e : R<r) :
    let D:=fun t=>Real.exp (-(χ t)); let S:=qArealSpeed D (qAF M)
    HasDerivAt (Polar.baseFlux S (deriv φ)) (D r*r^2*qPotentialD g (φ r)) r := by
  let D:=fun t=>Real.exp (-(χ t))
  have Dd:=((A.lapse r e).neg).exp
  have Fd:=qMetricF_jet A e
  have B:=A.kg r e
  have B': qAF M r*deriv (deriv φ) r+
      (qAFP g γ M φ r+2*qAF M r/r-qChiPrime γ φ r*qAF M r)*deriv φ r=qPotentialD g (φ r):=by
    unfold qArealKGValue at B
    exact sub_eq_zero.mp B
  dsimp only
  apply ((((hasDerivAt_id' r).fun_pow 2).fun_mul (Dd.fun_mul Fd)).fun_mul
    (A.scalar₂ r e).hasDerivAt).congr_deriv
  rw [←B']; dsimp [D]
  field_simp [(A.radius.trans e).ne']; ring

def QPolarEquationAt (g : ℝ) (D S Φ : ℝ→ℝ) (u Arr Atr T : ℝ→ℂ) (z : ℂ) (lam r : ℝ) :=
  Polar.rawKG D S (deriv Φ) u Arr Atr T z lam (qPotentialD g (Φ r)) (Polar.profileMass g (Φ r)) r =
  Polar.probeKG D S u z lam (Polar.profileMass g (Φ r)) r+
    Polar.metricForcing D S (deriv Φ) Arr Atr T z r

set_option maxHeartbeats 600000 in
theorem actual_ordered_longitudinal_KG (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0,
    let R:=qTR g γ a; let D:=qThermalHessianD g γ a; let F:=qThermalHessianF g γ a
    let S:=qArealSpeed D F; let Φ:=qThermalHessianPhi g γ a
    ∀ (z : ℂ) (lam : ℝ) (u Arr Atr T : ℝ→ℂ) (r : ℝ),R<r →
    DifferentiableAt ℝ (Polar.polarMomentum S u) r → DifferentiableAt ℝ T r →
    DifferentiableAt ℝ (Polar.inverseRadialSource D S (deriv Φ) Arr) r →
    QPolarEquationAt g D S Φ u Arr Atr T z lam r := by
  filter_upwards [qThermal_path g γ] with a P
  dsimp only
  intro z lam u Arr Atr T r er mom tr inv
  exact Polar.physical_coupled_KG mom tr inv (qPolar_background_flux P.2.self_of_nhds er) z lam _

#print axioms actual_ordered_longitudinal_KG
end AdS4CFT3.Scalar.Thermal
