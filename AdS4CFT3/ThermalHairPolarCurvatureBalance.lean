import AdS4CFT3.ThermalHairPolarOrderedScalarEquation

/-!
# Curvature and smoothness identities on the archived nonlinear black hole

The scalar (sound) trace reduction uses D r²L = −D−S−rS′, where
L=−3+2γV(φ) is the actual angular Einstein multiplier. This is proved
from the original mass and lapse equations; neither a vacuum lapse
nor F=r²−1 is silently substituted. Its companion D′/D=γr(φ′)²
will enter the coupling and the remaining orbit Einstein constraints.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal
open Set Filter
open scoped Topology

def qPolarMultiplier (g γ : ℝ) (φ : ℝ→ℝ) (r : ℝ) := -3+2*γ*qPotential g (φ r)

theorem qPolar_angular_balance {g γ R : ℝ} {M χ φ : ℝ→ℝ}
    (A : QArealExterior g γ R M χ φ) {r : ℝ} (e : R<r) :
    let D:=fun t=>Real.exp (-(χ t)); let S:=qArealSpeed D (qAF M)
    D r*r^2*qPolarMultiplier g γ φ r = -D r-S r-r*deriv S r := by
  let D:=fun t=>Real.exp (-(χ t))
  have d:=((A.lapse r e).neg).exp
  have s:HasDerivAt (qArealSpeed D (qAF M))
      (Real.exp (-(χ r))*(-qChiPrime γ φ r)*qAF M r+Real.exp (-(χ r))*qAFP g γ M φ r) r:=
    d.fun_mul (qMetricF_jet A e)
  change D r*r^2*qPolarMultiplier g γ φ r= -D r-qArealSpeed D (qAF M) r-r*deriv (qArealSpeed D (qAF M)) r
  rw [s.deriv]; unfold qArealSpeed qAF qAFP qBlackD qMassPrime qChiPrime qPolarMultiplier D qBlack
  field_simp [(A.radius.trans e).ne']; ring

theorem qPolar_lapse_ratio {g γ R : ℝ} {M χ φ : ℝ→ℝ}
    (A : QArealExterior g γ R M χ φ) {r : ℝ} (e : R<r) :
    let D:=fun t=>Real.exp (-(χ t)); deriv D r/D r=γ*r*(deriv φ r)^2 := by
  have d:HasDerivAt (fun t=>Real.exp (-(χ t))) (Real.exp (-(χ r))*(-qChiPrime γ φ r)) r:=((A.lapse r e).neg).exp
  dsimp only
  rw [d.deriv]
  unfold qChiPrime
  field_simp [Real.exp_ne_zero] <;> ring

/-- Signed distance factors are kept separate from regularity at the
horizon: the following supplies smooth data only at exterior radii. -/
structure QPolarBackData (g γ R : ℝ) (D S φ : ℝ→ℝ) : Prop where
  radius : 0<R
  lapse : ∀ r,R<r → 0<D r
  speed : ∀ r,R<r → 0<S r
  lapseSmooth : ∀ r,R<r → DifferentiableAt ℝ D r
  speedSmooth : ∀ r,R<r → DifferentiableAt ℝ S r
  kg : ∀ r,R<r → HasDerivAt (Polar.baseFlux S (deriv φ))
    (D r*r^2*qPotentialD g (φ r)) r
  angular : ∀ r,R<r → D r*r^2*qPolarMultiplier g γ φ r= -D r-S r-r*deriv S r
  logLapse : ∀ r,R<r → deriv D r/D r=γ*r*(deriv φ r)^2

theorem qPolarBackData_of_areal {g γ R : ℝ} {M χ φ : ℝ→ℝ}
    (A : QArealExterior g γ R M χ φ) :
    let D:=fun t=>Real.exp (-(χ t)); let S:=qArealSpeed D (qAF M)
    QPolarBackData g γ R D S φ := by
  dsimp only
  refine ⟨A.radius,fun _ _=>Real.exp_pos _,fun r e=>mul_pos (Real.exp_pos _) (A.black r e),
    fun r e=>((A.lapse r e).neg.exp).differentiableAt,fun r e=>?_,
    fun _ e=>qPolar_background_flux A e,fun _ e=>qPolar_angular_balance A e,fun _ e=>qPolar_lapse_ratio A e⟩
  exact (((A.lapse r e).neg.exp).fun_mul (qMetricF_jet A e)).differentiableAt

theorem actual_ordered_polar_background (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0,QPolarBackData g γ (qTR g γ a) (qThermalHessianD g γ a)
      (qArealSpeed (qThermalHessianD g γ a) (qThermalHessianF g γ a))
      (qThermalHessianPhi g γ a) := by
  filter_upwards [qThermal_path g γ] with a P
  exact qPolarBackData_of_areal P.2.self_of_nhds

#print axioms actual_ordered_polar_background
end AdS4CFT3.Scalar.Thermal
